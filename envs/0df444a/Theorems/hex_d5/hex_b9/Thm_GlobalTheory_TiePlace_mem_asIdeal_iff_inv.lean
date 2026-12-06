-- Prove2me | Theorems.hex_d5.hex_b9.Thm_GlobalTheory_TiePlace_mem_asIdeal_iff_inv
-- name    : GlobalTheory.TiePlace.mem_asIdeal_iff_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:15:51.592561+00:00
-- url     : https://prove2.me/theorems/d5b95753-38e5-58e3-960b-30dcefae4a4b
-- title:
--   Tie Place: mem as Ideal iff inv
-- statement:
--   The Tie Place construction uses the mem as Ideal iff inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIdentificationPlaceEqInducedRealPlace.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalIdentificationPlaceEqInducedRealPlace.lean#L100-L112

import Mathlib
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_2f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdentificationPlaceEqInducedRealPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TiePlace

theorem GlobalTheory.TiePlace.mem_asIdeal_iff_inv {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (v : HeightOneSpectrum R) (x : R) :
    x ∈ v.asIdeal ↔ x = 0 ∨ (algebraMap K (v.adicCompletion K) (algebraMap R K x))⁻¹ ∉ v.adicCompletionIntegers K := by sorry

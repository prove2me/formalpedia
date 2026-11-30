-- Prove2me | Theorems.hex_7f.hex_93.Thm_GlobalTheory_Mem_Chr_unitPart_of_isUnitAt
-- name    : GlobalTheory.Mem.Chr.unitPart_of_isUnitAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:12:16.479116+00:00
-- url     : https://prove2.me/theorems/7f934fb9-464d-59f0-aef6-2aeba55a2671
-- title:
--   Chr: unit Part of is Unit At
-- statement:
--   The Chr construction uses the unit Part of is Unit At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTameLocOfResidue.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTameLocOfResidue.lean#L53-L57

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameLocOfResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L))

theorem GlobalTheory.Mem.Chr.unitPart_of_isUnitAt {x : (v.adicCompletion L)ˣ} (hx : IsUnitAt v x) : unitPart v x = x := by sorry

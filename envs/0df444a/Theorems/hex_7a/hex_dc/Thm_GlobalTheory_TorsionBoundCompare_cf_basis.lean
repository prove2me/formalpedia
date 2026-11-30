-- Prove2me | Theorems.hex_7a.hex_dc.Thm_GlobalTheory_TorsionBoundCompare_cf_basis
-- name    : GlobalTheory.TorsionBoundCompare.cf_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:56:22.268412+00:00
-- url     : https://prove2.me/theorems/7adc22bd-6a31-4bc5-905b-eeab0a08b0aa
-- title:
--   Torsion Bound Compare: cf basis
-- statement:
--   The Torsion Bound Compare construction uses the cf basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L173-L176

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct
variable {Z O R R' : Type} [CommRing Z] [CommRing O] [CommRing R] [CommRing R'] [Algebra Z O]
  [Algebra Z R] [Algebra Z R']

theorem GlobalTheory.TorsionBoundCompare.cf_basis {J : Type} [Fintype J] (o : Module.Basis J Z O) (w : J → R) (j : J) :
    cf (o.coord j) (∑ k, o k ⊗ₜ[Z] w k) = w j := by sorry

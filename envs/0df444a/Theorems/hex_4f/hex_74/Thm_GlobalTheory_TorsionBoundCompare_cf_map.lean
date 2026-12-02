-- Prove2me | Theorems.hex_4f.hex_74.Thm_GlobalTheory_TorsionBoundCompare_cf_map
-- name    : GlobalTheory.TorsionBoundCompare.cf_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:43:00.032017+00:00
-- url     : https://prove2.me/theorems/4f747a2c-abb4-5853-b05e-25bf5ae0fe81
-- title:
--   Torsion Bound Compare: cf map
-- statement:
--   The Torsion Bound Compare construction uses the cf map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InclWFrobIter.lean#L156-L161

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

theorem GlobalTheory.TorsionBoundCompare.cf_map (lam : O →ₗ[Z] Z) (f : R →ₐ[Z] R') (x : O ⊗[Z] R) :
    cf lam (Algebra.TensorProduct.map (AlgHom.id O O) f x) = f (cf lam x) := by sorry

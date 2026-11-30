-- Prove2me | Theorems.hex_50.hex_43.Thm_Formalism_L2_SG_GoodFamilyMass_moves_of
-- name    : Formalism.L2.SG.GoodFamilyMass.moves_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:42.322013+00:00
-- url     : https://prove2.me/theorems/5043cdf9-2644-5267-8ab0-90bb8f25fdbe
-- title:
--   Good Family Mass: moves of
-- statement:
--   The Good Family Mass construction uses the moves of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L422-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L422-L438

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}

theorem Formalism.L2.SG.GoodFamilyMass.moves_of (hsp : M.split = none) {P : FPair H r} {d d' : Datum P} {t t' : Term V M r}
    (ht : IsTermOver P d t) (ht' : IsTermOver P d' t') {g s : V ≃ₗ[E] V} (hg : g ∈ P.UW0) (hs : s ∈ P.St)
    (he : t'.abelian₂ = img g (img s t.abelian₂)) : Datum.Moves g d d' := by sorry

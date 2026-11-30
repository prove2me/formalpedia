-- Prove2me | Theorems.hex_6f.hex_bb.Thm_Formalism_L2_SG_GoodFamilyMass_lset_move
-- name    : Formalism.L2.SG.GoodFamilyMass.lset_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:04:42.982796+00:00
-- url     : https://prove2.me/theorems/6fbb2814-8312-5f16-9b9f-f561ae930b82
-- title:
--   Good Family Mass: lset move
-- statement:
--   The Good Family Mass construction uses the lset move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L164-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsUnitaryAndFixesFramesOfMemComplementUnitary.lean#L164-L220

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

theorem Formalism.L2.SG.GoodFamilyMass.lset_move (Fr : FrameD H r) {g s : V ≃ₗ[E] V} (hgu : IsUnitary H g) (hgX : ∀ x ∈ H.X Fr.f, g x = x)
    (hs : s ∈ Fr.N) {Λ Λ' : Submodule M.L.O V} (he : Λ' = img g (img s Λ)) (x y : ↥(H.perp (H.X Fr.f)))
    (hxy : (y : V) = g x) :
    H.mkW Fr.f x ∈ H.Lset Λ Fr.f ↔ H.mkW Fr.f y ∈ H.Lset Λ' Fr.f := by sorry

-- Prove2me | Theorems.hex_79.hex_0c.Thm_GlobalTheory_LevelActionPinned_mulVec_mul_congr
-- name    : GlobalTheory.LevelActionPinned.mulVec_mul_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:38:06.914214+00:00
-- url     : https://prove2.me/theorems/790ceee6-c9e3-5401-b095-e0509d126253
-- title:
--   Level Action Pinned: mul Vec mul congr
-- statement:
--   The Level Action Pinned construction uses the mul Vec mul congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVecMemOfFrame.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MulVecMemOfFrame.lean#L88-L91

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (e : A ≃+* B) (S : Subring B) (β : GL (Fin n) B)
  {P Q : AddSubgroup (Fin n → A)} {𝔞 : Set A}

theorem GlobalTheory.LevelActionPinned.mulVec_mul_congr {k g h u : Matrix (Fin n) (Fin n) A} {x w : Fin n → A} {M : ℕ} (hk : k = g * (h * u))
    (hu : u *ᵥ x - x = M • w) : k *ᵥ x - g *ᵥ h *ᵥ x = M • g *ᵥ h *ᵥ w := by sorry

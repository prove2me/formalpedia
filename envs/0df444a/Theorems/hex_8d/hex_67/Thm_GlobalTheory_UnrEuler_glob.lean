-- Prove2me | Theorems.hex_8d.hex_67.Thm_GlobalTheory_UnrEuler_glob
-- name    : GlobalTheory.UnrEuler.glob
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:52:58.470732+00:00
-- url     : https://prove2.me/theorems/8d67cab8-ece9-5f04-b734-80b4f3f709f9
-- title:
--   Unr Euler: glob
-- statement:
--   The Unr Euler construction uses the glob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdA.lean#L18-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdA.lean#L18-L70

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMulStatement
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompatStatement
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompatStatement
import Definitions.hex_58.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLineStatement
import Definitions.hex_d4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphismStatement
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_f7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeLtStatement
import Definitions.hex_cc.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLtStatement
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrEuler.glob (σ : E →ₐ[F] E) (B : Base F E) {b a' : ℕ} (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')) (hC : CfgA B G G₁ H H') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W) (hX : IsTriple B G X om om') :
    Converges (above E (X.T : Set (Pl F))) (charFam X.ν) (((b + 2 - a') / 2 : ℕ) : ℂ) ∧
    HasProd (fun v : {v : Pl F // v ∉ (X.T : Set (Pl F))} =>
        unrFac X.ν (idA σ H.𝔟 H'.𝔟) (((b + 2 - a') / 2 : ℕ) : ℂ) v.1)
      (((idealVal X.ν H.𝔟 * idealVal X.ν H'.𝔟 : ℂˣ) : ℂ) * (nrm (idA σ H.𝔟 H'.𝔟) : ℂ) ^ (-((((b + 2 - a') / 2 : ℕ) : ℂ))) *
        charL X.ν (X.S₀ : Set (Pl F)) (((b + 2 - a') / 2 : ℕ) : ℂ)) := by sorry

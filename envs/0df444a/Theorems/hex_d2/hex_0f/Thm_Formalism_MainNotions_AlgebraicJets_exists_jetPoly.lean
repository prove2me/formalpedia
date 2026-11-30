-- Prove2me | Theorems.hex_d2.hex_0f.Thm_Formalism_MainNotions_AlgebraicJets_exists_jetPoly
-- name    : Formalism.MainNotions.AlgebraicJets.exists_jetPoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:00:28.229554+00:00
-- url     : https://prove2.me/theorems/d20f66ff-9418-4d53-8bb4-be8b2e0cdb61
-- title:
--   Algebraic Jets: exists jet Poly
-- statement:
--   The Algebraic Jets construction uses the exists jet Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlgebraicJets.lean#L177-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/AlgebraicJets.lean#L177-L197

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_8a.hex_54.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlgebraicJets
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.AlgebraicJets
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3

theorem Formalism.MainNotions.AlgebraicJets.exists_jetPoly (D : D7) (F : IntermediateField ℚ ℂ) {N N' : ℕ} (s : D.what₂.Tau → F) (Q₀ : MvPolynomial (GL3Theta.FrV D N) F)
    (G : VC D N N' → ℂ) (hG : CoefIn D G F) :
    ∃ R : MvPolynomial (GL3Theta.FrV D N') F, ∀ f : D.what₂.Tau → Matrix (Fin N') (Fin N') ℂ,
      evF D F f R = GL3Theta.applyAt0 D (GL3Theta.polD D (fun τ => (s τ : ℂ)) (MvPolynomial.map (algebraMap F ℂ) Q₀) f) G := by sorry

-- Prove2me | Theorems.hex_4b.hex_69.Thm_P2M_GlobalTheory_HeightCounting_FitTw_psiL_gal__0259e423b7f8
-- name    : P2M_GlobalTheory_HeightCounting_FitTw_psiL_gal__0259e423b7f8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:45:35.715918+00:00
-- url     : https://prove2.me/theorems/4b69a3c6-8a43-54df-8784-d9c558c31177
-- title:
--   P2 M Global Theory Height Counting Fit Tw psi L gal  0259e423b7f8: P2 M Global Theory Height Counting Fit Tw psi L gal  0259e423b7f8
-- statement:
--   The P2 M Global Theory Height Counting Fit Tw psi L gal  0259e423b7f8 construction uses the P2 M Global Theory Height Counting Fit Tw psi L gal  0259e423b7f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L203-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L203-L214

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1

theorem P2M_GlobalTheory_HeightCounting_FitTw_psiL_gal__0259e423b7f8 {D : D7} {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C} (T : NCharTied D cf C tp)
    (nct : NChTie D C) (hψ : PsiChoiceCompatible D cf C tp) (K : NC.NChiData D) (h0 : ∀ x, K.etaT.χ x = cf.eta.1 x)
    (h1 : ∀ (j : Fin D.R.m) x, (K.mu0 (j.1 + 1)).χ x = (cf.mu0 j).1 x)
    (h2 : ∀ s x, (K.del s).χ x = (cf.delAt (D.ntw.l s)).1 x)
    (hr : ∀ s j (b : Bool), 1 ≤ j → j ≤ D.R.m → NC.Read D.nd.plOm.1 (D.ntw.chi1 s j b)
      (algebraMap (D.ntw.O0 s) (FractionRing (D.ntw.O0 s))) (if b then D.ntw.emb0 s else D.ntw.emb0b s) (NC.complexEmbeddingRestrictedToSubfield D)
      (K.firstHeckeCharacter s j) (-(D.R.r : ℤ))) (a : D.nd.Loc) :
    IsGalOf D a Set.univ (D.ntw.psiL a) (tp.psi (D.nd.w a)) 0 := by sorry

alias «GlobalTheory».«HeightCounting».«FitTw».«psiL_gal'» := P2M_GlobalTheory_HeightCounting_FitTw_psiL_gal__0259e423b7f8

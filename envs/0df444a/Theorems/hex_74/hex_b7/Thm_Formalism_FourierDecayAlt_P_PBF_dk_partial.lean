-- Prove2me | Theorems.hex_74.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBF_dk_partial
-- name    : Formalism.FourierDecayAlt.P.PBF.dk_partial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:22.95751+00:00
-- url     : https://prove2.me/theorems/74b71907-a06b-5176-a508-08210ae1913f
-- title:
--   PBF: dk partial
-- statement:
--   The PBF construction uses the dk partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormPositivity.lean#L237-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormPositivity.lean#L237-L272

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
variable {U : Submodule ℂ V} {β : V → V → ℂ}

theorem Formalism.FourierDecayAlt.P.PBF.dk_partial (hβ : SesqCls U β) (QQ : ℂ → M2 (Q.Pr V)) (q : ℂ → ℂ) (w L : List (Letter ℂ S))
    (hS : IsStart QQ q) (hD : FormPairingAction.DKHyp q w L)
    (hPs : Ps QQ q w L ∈ entSub (adjB U β hβ))
    (hRR : ∀ a b, ∀ x ∈ U, (RRw QQ (L ++ w) a b).1 x ∈ U)
    (hPos : ∀ X : Ix S → V, InU U X → 0 ≤ (pairS β (actP (RRw QQ (L ++ w)) X) X).re ∧
      (pairS β (actP (RRw QQ (L ++ w)) X) X).im = 0)
    (X₁ X₂ : Ix S → V) (h1 : InU U X₁) (h2 : InU U X₂) :
    (pairS β (actP (RRw QQ (L ++ w)) X₁) X₁ * pairS β (actP (RRw QQ (L.map dl ++ w)) X₂) X₂ /
        (L.map fun l => qw q w l.pt).prod).im = 0 ∧
    ‖pairS β (actP (JL L * RRw QQ w) X₁) X₂‖ ^ 2 ≤
      (pairS β (actP (RRw QQ (L ++ w)) X₁) X₁ * pairS β (actP (RRw QQ (L.map dl ++ w)) X₂) X₂ /
        (L.map fun l => qw q w l.pt).prod).re := by sorry

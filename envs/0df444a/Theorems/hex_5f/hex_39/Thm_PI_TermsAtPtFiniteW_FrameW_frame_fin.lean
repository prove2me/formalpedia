-- Prove2me | Theorems.hex_5f.hex_39.Thm_PI_TermsAtPtFiniteW_FrameW_frame_fin
-- name    : PI.TermsAtPtFiniteW.FrameW.frame_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:27:46.456196+00:00
-- url     : https://prove2.me/theorems/5f396a3e-4f1a-56a5-a5fd-dc343e0bf928
-- title:
--   Frame W: frame fin
-- statement:
--   The Frame W construction uses the frame fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L105-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean#L105-L127

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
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
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.FrameW.frame_fin (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (b : 𝓞 D.host.E)
    (B : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)) (hB : UpB b B)
    (nH nL : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hnHe : ∀ j, nH (F0.e j) = F0.e j)
    (hnHz : nH F0.z = F0.z + ∑ c, ((B (Fin.castSucc c) (Fin.last D.R.rS) : 𝓞 D.host.E) : D.host.E) • F0.e c)
    (hnLe : ∀ i, nL (F0.e i) = ∑ c, ((B (Fin.castSucc c) (Fin.castSucc i) : 𝓞 D.host.E) : D.host.E) • F0.e c)
    (hnLz : nL F0.z = F0.z) (j : Fin (D.R.rS + 1)) :
    (nH * nL) (frame (lf D F0) j) = ∑ c, ((B c j : 𝓞 D.host.E) : D.host.E) • frame (lf D F0) c := by sorry

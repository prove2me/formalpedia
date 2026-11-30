-- Prove2me | Theorems.hex_a5.hex_f5.Thm_Formalism_L2_Pj_LawsM_phiAd_leftInv
-- name    : Formalism.L2.Pj.LawsM.phiAd_leftInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:29:25.16005+00:00
-- url     : https://prove2.me/theorems/a5f526ff-8cd4-51f0-8f75-116d3fe2449d
-- title:
--   Laws M: phi Ad left Inv
-- statement:
--   The Laws M construction uses the phi Ad left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L139-L145

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_bd.hex_d7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChiProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Pj.LawsM.phiAd_leftInv {D : D7} {T : Core D} (h : LawsM T) {j : ℕ} (hj : InR D j) {σ : T.Q.c.F →+* ℂ}
    (hσ : GoodEmb T.Q.c σ) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n) {f : T.R j}
    (hf : f ∈ sec (T.Q.Xo j) T.Q.c a n) :
    ∀ γ ∈ GQ (T.V j σ), ∀ g, T.phiAd j σ a f (γ * g) = T.phiAd j σ a f g := by sorry

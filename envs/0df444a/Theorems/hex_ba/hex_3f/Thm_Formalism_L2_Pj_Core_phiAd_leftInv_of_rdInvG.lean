-- Prove2me | Theorems.hex_ba.hex_3f.Thm_Formalism_L2_Pj_Core_phiAd_leftInv_of_rdInvG
-- name    : Formalism.L2.Pj.Core.phiAd_leftInv_of_rdInvG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:29:32.514806+00:00
-- url     : https://prove2.me/theorems/ba3fb52f-1bfc-58bc-8f9c-d43312f2c8be
-- title:
--   Core: phi Ad left Inv of rd Inv G
-- statement:
--   The Core construction uses the phi Ad left Inv of rd Inv G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L126-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ChiProofs.lean#L126-L135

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
open Formalism.L2.Pj.Core
variable {D : D7} (T : Core D)

theorem Formalism.L2.Pj.Core.phiAd_leftInv_of_rdInvG {j : ℕ} {σ : T.Q.c.F →+* ℂ} (hR : RdInvG (T.U j σ))
    (hdU : ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif (T.V j σ) (T.dict j σ) (T.Kf j σ) th hr)
    (hm : MuUnit (T.V j σ) (T.dict j σ) (T.mu j σ)) {a : (D.host.E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdn : Dom a n)
    {f : T.R j} (hf : f ∈ sec (T.Q.Xo j) T.Q.c a n) :
    ∀ γ ∈ GQ (T.V j σ), ∀ g, T.phiAd j σ a f (γ * g) = T.phiAd j σ a f g := by sorry

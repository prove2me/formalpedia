-- Prove2me | Theorems.hex_aa.hex_f0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_ties
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_ties
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:24:56.9574+00:00
-- url     : https://prove2.me/theorems/aaf0478e-3457-5bcb-a8db-a9cf6fb0599d
-- title:
--   Pf: nc ties
-- statement:
--   The Pf construction uses the nc ties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L76-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcCGNonneg.lean#L76-L163

import Definitions.hex_0b.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LambdaIndexTwo
import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_ties (X : Formalism.MainNotions.G.Inst D L) (Y : Formalism.MainNotions.G.LatInst D) (hT : GatTies D) (hL : Formalism.MainNotions.G.LatTied hT X Y)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (t0 : Formalism.MainNotions.G.HH D) (ht0 : t0 ∈ Formalism.MainNotions.G.reps X (D.what₂.places.resChar w)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    let v := Y.vOf u w hg t0
    let Fl := Y.Fl u w hg
    (∀ s ∈ Fl.TT v, nc_ya X Y u w hg t0 s ≤ al (Fl.TT v) ((D.gat u w hg).P.lam0 v) s) ∧
    (∀ s, 0 ≤ al (Fl.TT v) ((D.gat u w hg).P.lam0 v) s) ∧
    (∀ s, (cap Fl.t (Fl.TT v) ((D.gat u w hg).P.lam0 v) (Fl.w v) j s : ℝ) ≤ nc_zc X Y u w hg t0 j s) ∧
    (∀ s, 0 ≤ cap Fl.t (Fl.TT v) ((D.gat u w hg).P.lam0 v) (Fl.w v) j s) := by sorry

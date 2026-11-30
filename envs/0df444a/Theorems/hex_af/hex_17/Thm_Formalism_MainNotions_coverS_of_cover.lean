-- Prove2me | Theorems.hex_af.hex_17.Thm_Formalism_MainNotions_coverS_of_cover
-- name    : Formalism.MainNotions.coverS_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:03:31.284857+00:00
-- url     : https://prove2.me/theorems/af17e47b-aa5d-5757-bf0e-554606957c13
-- title:
--   Main Notions: cover S of cover
-- statement:
--   The Main Notions construction uses the cover S of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L47-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/FamCore.lean#L47-L65

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.coverS_of_cover {Ix : Type} {D : Ix → D7} (L : ∀ i, SizeData₂ (D i)) (TTn : Finset ℕ) (bTop : ℝ)
    (hTT : ∀ i, (D i).host.TT.image Formalism.HC.Frame.A.val = TTn) (hb : ∀ i (t : (D i).host.TT), ((L i).bT t : ℝ) ≤ bTop)
    (cov : ∀ (i0 : Ix) (u0 : ℕ) (a b : ℕ → ℤ), u0 < (D i0).R.n →
      (∀ t ∈ TTn, aWin (L i0) (a t) ∧ (L i0).sc.b' ≤ (b t : ℝ) ∧ (b t : ℝ) ≤ bTop) →
      ∃ i : Ix, (D i).host.u0.val = u0 ∧
        ∀ t : (D i).host.TT, (L i).aT t = a (t : (D i).R.A).val ∧
          (L i).bT t = b (t : (D i).R.A).val)
    (i0 : Ix) (u0 : ℕ) (hu : u0 < (D i0).R.n) :
    ∃ i : Ix, (D i).host.u0.val = u0 ∧
      ∀ (t : (D i).host.TT) (t0 : (D i0).host.TT),
        (t : (D i).R.A).val = (t0 : (D i0).R.A).val →
          (L i).aT t = (L i0).aT t0 ∧ (L i).bT t = (L i0).bT t0 := by sorry

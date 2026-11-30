-- Prove2me | Theorems.hex_b9.hex_df.Thm_P2M_LateralTheory_E_GenPf_locGen__9b04e3beef4e
-- name    : P2M_LateralTheory_E_GenPf_locGen__9b04e3beef4e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:39.829+00:00
-- url     : https://prove2.me/theorems/b9dffd86-8d58-503b-a304-05531dada762
-- title:
--   P2 M Lateral Theory E Gen Pf loc Gen  9b04e3beef4e: P2 M Lateral Theory E Gen Pf loc Gen  9b04e3beef4e
-- statement:
--   The P2 M Lateral Theory E Gen Pf loc Gen  9b04e3beef4e construction uses the P2 M Lateral Theory E Gen Pf loc Gen  9b04e3beef4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResSmulGen.lean#L144-L150

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_75.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ResSmulGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.MulPf LateralTheory.E.TwistTrivial
open LateralTheory LateralTheory.E LateralTheory.E.GenPf

theorem P2M_LateralTheory_E_GenPf_locGen__9b04e3beef4e (hR : RootPow) {q : ℕ} {j : ℤ} {X : Scheme.{0}} (ζ : Prim q Γ(X, ⊤)) (x : Sec (tw q j) X) :
    ∃ S ∈ Scheme.etaleTopology X, ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X), S f →
      ∃ c : ULift.{1} (ZMod q), Sec.res f x = c • twGen j (ζ.map f.appTop.hom) := by sorry

alias «LateralTheory».«E».«GenPf».«locGen'» := P2M_LateralTheory_E_GenPf_locGen__9b04e3beef4e

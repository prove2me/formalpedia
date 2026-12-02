-- Prove2me | Theorems.hex_61.hex_70.Thm_LateralTheory_E_ZariskiLocalCech_iInf_basicOpen
-- name    : LateralTheory.E.ZariskiLocalCech.iInf_basicOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:40:44.127255+00:00
-- url     : https://prove2.me/theorems/6170d6cd-bb02-535e-912c-399a6e8d9b83
-- title:
--   Zariski Local Cech: i Inf basic Open
-- statement:
--   The Zariski Local Cech construction uses the i Inf basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ZariskiLocalCech.lean#L58-L61

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZariskiLocalCech

theorem LateralTheory.E.ZariskiLocalCech.iInf_basicOpen {X : Scheme.{0}} {A : X.Opens} {n : ℕ} (f : Fin (n + 1) → Γ(X, A)) :
    (⨅ k, X.basicOpen (f k)) = X.basicOpen (∏ k, f k) := by sorry

-- Prove2me | Theorems.hex_81.hex_fa.Thm_CityOkamoto_okamoto_reset
-- name    : CityOkamoto.okamoto_reset
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:58.891522+00:00
-- url     : https://prove2.me/theorems/81fa64ce-9972-5404-ae6a-8d10a4917372
-- title:
--   Reset lemma for active Okamoto impersonators
-- statement:
--   For every active impersonator with success probability $\varepsilon$, the rewinding in `okaRed` produces two accepting transcripts with distinct challenges with probability at least $$\varepsilon^2-\frac{\varepsilon}{|C|}.$$
-- source:
--   https://cryptology.city

import Definitions.hex_81.hex_cb.Def_CityOkamoto

open scoped ENNReal
open CryptologyCity

namespace CityOkamoto


/-- **Reset lemma for active Okamoto impersonators.** With `ε = okaActiveAdv`, the rewinding
in `okaRed` produces two accepting transcripts with distinct challenges with probability at
least `ε² - ε/|C|`. -/
theorem okamoto_reset {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ) [Fact p.Prime]
    (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    {St : Type*} (A : OkamotoActiveImpersonator G p St) :
    (okaActiveAdv g p C hC A).toReal ^ 2 - (okaActiveAdv g p C hC A).toReal / C.card ≤
      (okaForkGame g p C hC A true).toReal := by sorry

end CityOkamoto

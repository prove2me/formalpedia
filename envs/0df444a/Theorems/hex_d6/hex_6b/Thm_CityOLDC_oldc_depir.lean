-- Prove2me | Theorems.hex_d6.hex_6b.Thm_CityOLDC_oldc_depir
-- name    : CityOLDC.oldc_depir
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:35:54.849615+00:00
-- url     : https://prove2.me/theorems/d66b4c3a-5d15-51f0-bd2b-2070beb4e0c8
-- title:
--   OLDC plus encrypted codeword symbols give passive-server SK-DEPIR
-- statement:
--   For every OLDC $S$, every SKE $E$ on its symbols, every symbol $\gamma_0$, every database $x$, fixed indices $j_1,\dots,j_L$, challenge indices $i_0,i_1$ and every distinguisher $A$ (seeing the encrypted table, $L$ query tuples and the challenge tuple),
--   $$\mathrm{advPD}_{\mathrm{compile}(S,E)}(x,j,i_0,i_1;A)\le\mathrm{advSKE}_{\gamma_0}(\mathrm{skeRed}_{i_0}(A))+\mathrm{advSKE}_{\gamma_0}(\mathrm{skeRed}_{i_1}(A))+\mathrm{Adv}^{\mathrm{oldc}}_{S,L}(\mathrm{oldcRed}(A)).$$
-- source:
--   Boyle–Ishai–Pass–Wootters, Can We Access a Database Both Locally and Privately? (TCC 2017), https://eprint.iacr.org/2017/567; Canetti–Holmgren–Richelson, Towards Doubly Efficient Private Information Retrieval (TCC 2017), https://eprint.iacr.org/2017/568; Lin–Mook–Wichs, https://eprint.iacr.org/2025/552; BIPW17 §1.2, §5; CHR17 §4 (database encryption); LMW25 Def. 2.1

import Definitions.hex_4b.hex_4d.Def_CityOLDC

namespace CityOLDC

/-- **OLDC ⇒ passive-server SK-DEPIR** (BIPW17 §1.2 and §5; LMW25 §1, footnote 1). For a
fixed database `x`, fixed non-challenge indices `js : Fin L → Idx` and challenge pair
`(i₀, i₁)`, the LMW25 Def. 2.1 advantage of any distinguisher against `compile S E` is at most
the vector-encryption advantages of `skeRed` (for `i₀` and `i₁`) plus the OLDC advantage, with
oracle budget `L`, of `oldcRed`. -/
theorem oldc_depir (S : OLDC) (E : SKE S.Sym) (γ₀ : S.Sym) {L : ℕ} (x : S.Msg)
    (js : Fin L → S.Idx) (i₀ i₁ : S.Idx) (A : PDist S.Pos E.C S.q L) :
    advPD (compile S E) x js i₀ i₁ A ≤
      advSKE E γ₀ (skeRed S E x js i₀ A) + advSKE E γ₀ (skeRed S E x js i₁ A) +
        advOLDC S L (oldcRed S E γ₀ js i₀ i₁ A) := by
  sorry

end CityOLDC

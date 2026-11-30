-- Prove2me | Theorems.hex_74.hex_81.Thm_BraidDisk_artin_presentation
-- name    : BraidDisk.artin_presentation
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T02:02:28.941814+00:00
-- url     : https://prove2.me/theorems/74811c21-38bb-4f2e-81a7-92b023ea46e5
-- title:
--   Artin's presentation theorem for the braid group of the unit disk (Teorema 2.3.11)
-- statement:
--   **Artin's presentation theorem for the braid group of the unit disk** (the source's Teorema 2.3.11). For every $n \ge 2$ there exists a group isomorphism
--
--   $$e : B_n^{\mathrm{pres}} \simeq_* B_n^{\mathrm{geo}}$$
--
--   where $B_n^{\mathrm{pres}}$ is the abstract braid group by generators and relations (`BraidsLinksMCG.ArtinBraidGroup n`: generators $\sigma_1, \dots, \sigma_{n-1}$ indexed by $\mathrm{Fin}(n-1)$, with relations (1-1) $\sigma_i\sigma_j\sigma_i^{-1}\sigma_j^{-1}$ for $|i-j| \ge 2$ and (1-2) $\sigma_i\sigma_{i+1}\sigma_i = \sigma_{i+1}\sigma_i\sigma_{i+1}$), and $B_n^{\mathrm{geo}}$ is the braid group of the unit disk built from geometric braids modulo isotopy (`BraidGroup n`). The isomorphism is required to send each abstract generator to the class of the corresponding elementary geometric braid:
--
--   $$\forall\, i \in \mathrm{Fin}(n-1),\quad e\big(\sigma_i^{\mathrm{pres}}\big) = \big[\sigma_i^{\mathrm{geo}}\big].$$
--
--   This is the theorem the whole mission drives toward: it identifies the concrete quotient group of geometric braids with the finitely presented group, via the homomorphism `wordBraid` from the free group.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Teorema 2.3.11, p. 52

import Mathlib
import Definitions.hex_e7.hex_67.Def_BraidsLinksMCG_ArtinBraidGroup
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace BraidDisk
open scoped unitInterval

theorem artin_presentation (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : BraidsLinksMCG.ArtinBraidGroup n ≃* BraidGroup n,
      ∀ i : Fin (n - 1), e (BraidsLinksMCG.sigma i) = braidClass (eBraid n i) := by
  sorry

end BraidDisk

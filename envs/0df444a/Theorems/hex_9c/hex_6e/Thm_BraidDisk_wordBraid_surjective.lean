-- Prove2me | Theorems.hex_9c.hex_6e.Thm_BraidDisk_wordBraid_surjective
-- name    : BraidDisk.wordBraid_surjective
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T02:04:17.812191+00:00
-- url     : https://prove2.me/theorems/9c6e08f0-5acc-4e23-a411-62bf98fc6a5f
-- title:
--   Every braid is a word in the $\sigma_i$ (Proposição 2.3.9)
-- statement:
--   Generation (the source's Proposição 2.3.9): every $n$-braid can be written as a product of elementary braids and their inverses,
--
--   $$\beta = \sigma_{i_1}^{\varepsilon_1} \sigma_{i_2}^{\varepsilon_2} \cdots \sigma_{i_k}^{\varepsilon_k}, \qquad \varepsilon_\nu = \pm 1.$$
--
--   Formally: for every geometric braid $\beta$ (`GeoBraid n`) there exists a word $w$ in the free group on the index set $\mathrm{Fin}(n-1)$ such that the class of $\beta$ equals $w$ evaluated by the homomorphism `wordBraid n`, which sends the $i$-th free generator to the class of $\sigma_i$:
--
--   $$\forall\, \beta,\ \exists\, w \in F_{n-1},\quad [\beta] = \mathrm{wordBraid}_n(w).$$
--
--   This says precisely that $\{\sigma_1, \dots, \sigma_{n-1}\}$ generates $B_n$ — the surjectivity half of the presentation theorem.
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Proposição 2.3.9, p. 50

import Mathlib
import Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid

namespace BraidDisk
open scoped unitInterval

theorem wordBraid_surjective (n : ℕ) (hn : 2 ≤ n) (β : GeoBraid n) :
    ∃ w : FreeGroup (Fin (n - 1)), braidClass β = wordBraid n w := by
  sorry

end BraidDisk

-- Prove2me | Theorems.hex_a1.hex_fe.Thm_NetworkEquilibriumCLS_LinearNash_Diss_decoder_poly
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.decoder_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:04.733083+00:00
-- url     : https://prove2.me/theorems/a1fe7a74-91c7-51e0-8452-5bc1da874d82
-- title:
--   The solution map of Theorem 4.4.2 (read the input copy $x^0$) is polynomial-time
-- statement:
--   There is a polynomial-time computable function $g$ (`CookPvsNP.PolyTimeComputable`) such that the following holds for every well-formed normal-form NOR circuit $D$ and every colouring $b$ of the compiled graph $\mathrm{compile}(G_C)$. Given the pair consisting of the circuit code $\mathrm{enc}(D)$ and the colour list of $b$, in the input format of `SearchReduces`, $g$ returns `dissDecode D` of the restriction of $b$. This is the list of $n$ bits whose $k$-th bit is $1$ iff $x^0_k$ has a colour different from $F$.
--
--   This is the solution map of the reduction in Theorem 4.4.2: a local optimum of the cut is mapped to the input assignment held by the input nodes of copy $0$ (p.118).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, concluding paragraph (printed p.118): the solution is read off the nodes $x^0$

import Mathlib
import Definitions.hex_e1.hex_1e.Def_NetworkEquilibriumCLS_LinearNash_DissNet
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

theorem NetworkEquilibriumCLS.LinearNash.Diss.decoder_poly :
    ∃ g : List (Option (Bool ⊕ Bool)) → List Bool, CookPvsNP.PolyTimeComputable g ∧
      ∀ D : NetworkEquilibriumCLS.LinearNash.NorCkt, D.WF →
        ∀ b : Fin (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).size → Bool,
          g ((NetworkEquilibriumCLS.LinearNash.encNor D).map (some ∘ Sum.inl) ++
              none :: (List.ofFn b).map (some ∘ Sum.inr)) =
            NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D
              ((NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).restrict b) := by sorry

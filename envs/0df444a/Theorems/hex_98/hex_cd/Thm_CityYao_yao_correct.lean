-- Prove2me | Theorems.hex_98.hex_cd.Thm_CityYao_yao_correct
-- name    : CityYao.yao_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:18.407426+00:00
-- url     : https://prove2.me/theorems/98cddcca-6402-51fa-b990-8b0c20845e88
-- title:
--   Correctness of Yao's garbling with point-and-permute
-- statement:
--   For every well-formed circuit $C$, every function $F$, every input $x$ and all garbling coins, evaluating the garbled circuit `garble F C x c` on its encoded input (selecting rows by colour bits and decrypting with the two input keys) and decoding the output-wire labels with the permute bits yields exactly $C(x)$. Correctness is perfect and needs no property of $F$.
-- source:
--   Beaver–Micali–Rogaway, The Round Complexity of Secure Protocols, STOC 1990 (point-and-permute); Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Correctness of Yao's garbling with point-and-permute.** For every well-formed circuit,
every PRF `F` (no assumption on `F`), every input `x` and all garbling coins, evaluating the
garbled circuit on the encoded input and decoding gives `C(x)`. -/
theorem yao_correct {n G m κ : ℕ} (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (c : Coins n G κ) :
    decode C (garble F C x c) (ev F C (garble F C x c)) = eval C x := by sorry

end CityYao

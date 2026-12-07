-- Prove2me | Theorems.hex_b4.hex_4f.Thm_CityYao_freexor_correct
-- name    : CityYao.freexor_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:18.951677+00:00
-- url     : https://prove2.me/theorems/b44f36a8-d7ce-5582-8582-a9a61881457e
-- title:
--   Correctness of free-XOR garbling
-- statement:
--   For every well-formed circuit $C$, every $F$, every input $x$ and all free-XOR coins (keys, permute bits and any global offset $\Delta$), evaluating the free-XOR garbled circuit (XOR gates: XOR the input labels; other gates: point-and-permute decryption) and decoding yields exactly $C(x)$.
-- source:
--   Kolesnikov–Schneider, Improved Garbled Circuit: Free XOR Gates and Applications, ICALP 2008, https://doi.org/10.1007/978-3-540-70583-3_40

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Correctness of free-XOR garbling.** For every well-formed circuit, every PRF `F`, every
input `x` and all free-XOR coins (including any offset `Δ`), evaluating the free-XOR garbled
circuit on the encoded input and decoding gives `C(x)`. -/
theorem freexor_correct {n G m κ : ℕ} (F : Key κ → Tw G → Lab κ) (C : Circuit n G m)
    (hC : C.WF) (x : Fin n → Bool) (c : CoinsFX n G κ) :
    decode C (garbleFX F C x c) (evFX F C (garbleFX F C x c)) = eval C x := by sorry

end CityYao

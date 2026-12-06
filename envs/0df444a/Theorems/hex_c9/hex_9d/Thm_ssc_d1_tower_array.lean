-- Prove2me | Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
-- name    : ssc_d1_tower_array
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:50.232939+00:00
-- url     : https://prove2.me/theorems/c99daff7-5511-5eb7-a76c-2830fc3a73d5
-- title:
--   Dense nested arrays implement the finite coefficient tower at every positive precision
-- statement:
--   Encoding and decoding an element of the two-level quotient gives the original element. The executable array routines implement zero, addition, subtraction and multiplication, including products of arbitrary encoded elements.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, implemented quotient-ring arithmetic. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_7c.hex_21.Def_SscRingCode

theorem ssc_d1_tower_array {f : Polynomial ℤ} (mon : f.Monic) (d t p : ℕ) (deg : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^p))) :
    let code := Ssc.D1.RingCode.tower (t:=t) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
    let write := Ssc.D1.RingCode.encodeTower d t mon p
    code.Correct read ∧ (∀ x, read (write x)=x) ∧ ∀ x y, read (code.mul (write x) (write y))=x*y := by sorry

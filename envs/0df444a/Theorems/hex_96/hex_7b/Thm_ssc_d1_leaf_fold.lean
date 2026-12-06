-- Prove2me | Theorems.hex_96.hex_7b.Thm_ssc_d1_leaf_fold
-- name    : ssc_d1_leaf_fold
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:42.642319+00:00
-- url     : https://prove2.me/theorems/967bb6be-e099-5802-a994-0ea7d430302a
-- title:
--   Streaming enumeration of the contraction leaf
-- statement:
--   A depth-first fold visits the two Boolean extensions successively. Reading each vertex entry at its ordered port bits, multiplying these arrays and accumulating the assignments evaluates the complete leaf contraction.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, leaf computation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_5c.hex_34.Def_SscFiniteTree

theorem ssc_d1_leaf_fold {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (one : X) (unit : read one=1) {l r e : ℕ} (lp : Fin l → List (Fin e)) (rp : Fin r → List (Fin e))
    (left : Fin l → List Bool → X) (right : Fin r → List Bool → X) :
    read (ops.leafSum one lp rp left right)=
      ∑ x : Fin e → Bool, Ssc.D1.vertexProduct lp (fun v args => read (left v args)) x *
        Ssc.D1.vertexProduct rp (fun v args => read (right v args)) x := by sorry

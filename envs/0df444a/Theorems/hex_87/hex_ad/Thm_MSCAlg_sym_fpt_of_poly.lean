-- Prove2me | Theorems.hex_87.hex_ad.Thm_MSCAlg_sym_fpt_of_poly
-- name    : MSCAlg.sym_fpt_of_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:41:31.878777+00:00
-- url     : https://prove2.me/theorems/87ad5eda-55ed-5156-a6b8-d8a704dfdb3e
-- title:
--   FPT bridge: padded polynomial time to bit machines
-- statement:
--   FPT bridge from polynomial-time functions to bit machines on symbol words.
--
--   Let $e:A\to\Sigma^*$ be an input encoding, $\kappa:A\to\mathbb N$ a parameter, and $o:A\to\Sigma^*$ the desired output. Suppose:
--
--   1. a polynomial-time function $k$ recovers $\kappa(a)$ from $e(a)$;
--   2. a polynomial-time function $g$ maps $(e(a),1^{2^{\kappa(a)}})$ to $o(a)$.
--
--   Then one bit machine $M$ and a constant $C$ satisfy, for every $a$, that $M$ outputs $o(a)$ on input $e(a)$ within
--
--   $$
--   C\cdot 2^{C\kappa(a)}\,(|e(a)|+1)^{C}
--   $$
--
--   steps. This turns a padded polynomial-time computation into a machine whose running time is exponential only in the parameter.
-- source:
--   Li–Yang, Spatial Mixing and Deterministic Approximate Counting of Multi-spin Systems beyond Bounded Degree Graphs, proof of Theorem 1.4 (pp. 17-18)

import Definitions.hex_dc.hex_b8.Def_MultiSpinCounting_Positive_Encoding
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge

namespace MSCAlg
open Turing OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open MultiSpinCounting.Positive ChvatalOneHard398.SAT.Bridge

theorem sym_fpt_of_poly {α : Type} (ea : α → List Sym) (κ : α → ℕ) (out : α → List Sym)
    (kf : List Sym → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (g : List Sym × List Unit → List Sym) (hg : Poly g)
    (hga : ∀ a, g (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : BitMachine, ∀ a,
      Runs M (ea a) (out a) (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by sorry

end MSCAlg

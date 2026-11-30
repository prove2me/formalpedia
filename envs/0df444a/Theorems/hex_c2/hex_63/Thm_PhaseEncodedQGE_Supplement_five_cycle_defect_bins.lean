-- Prove2me | Theorems.hex_c2.hex_63.Thm_PhaseEncodedQGE_Supplement_five_cycle_defect_bins
-- name    : PhaseEncodedQGE.Supplement.five_cycle_defect_bins
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T06:50:20.766321+00:00
-- url     : https://prove2.me/theorems/c26317b1-4d87-5cf1-b2f4-bf42ea287f44
-- title:
--   Five-cycle bins in the three-defect histograms of a cubic graph
-- statement:
--   Let $G$ be a simple cubic graph on $n$ vertices with girth at least five. The three-defect extremal bin $(1,n-8)$ and its corresponding odd-reading bin each have multiplicity $5C_5(G)$, where $C_5(G)$ counts five-cycles by their edge sets. A triple in this bin corresponds to a five-cycle with a marked edge. This is the fourth entry of each histogram in Theorem A.16 of Miller and Lee, formalized with OpenAI Codex assistance under Alexander Richard Towell’s direction.
-- source:
--   Luke James Miller and Yugyung Lee, Structural Accessibility in Phase-Encoded Quantum Graph Embeddings, STOC 2027 submission #1417, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1417.pdf, Theorem A.16 parts (b) and (c), fourth entries, pp.18–19.

import Mathlib
import Definitions.hex_e4.hex_21.Def_PhaseEncodedQGE_Profile
import Definitions.hex_1c.hex_53.Def_PhaseEncodedQGE_Supplement_ClassValue
import Definitions.hex_47.hex_24.Def_PhaseEncodedQGE_Supplement_GraphCounts
open scoped ENat
open SimpleGraph PhaseEncodedQGE PhaseEncodedQGE.Supplement

theorem PhaseEncodedQGE.Supplement.five_cycle_defect_bins (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : IsCubic G) (hg : (5 : ℕ∞) ≤ G.girth) :
    ((((extremalHist G 3).map (fun q => ((q.1 : ℤ),(q.2 : ℤ)))).count (1,(n : ℤ)-8) : ℚ) =
      5 * (cycleCount G 5 : ℚ)) ∧
    (((oddHist G 3).count ((-1,-2),(-((n : ℤ)-10)-2,3*2-7)) : ℚ) =
      5 * (cycleCount G 5 : ℚ)) := by sorry

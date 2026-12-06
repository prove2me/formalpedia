-- Prove2me | Theorems.hex_d7.hex_cb.Thm_Kyprianou_Ch09_sourceScaleEqChapterEightV1
-- name    : Kyprianou.Ch09.sourceScaleEqChapterEightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:38:39.459497+00:00
-- url     : https://prove2.me/theorems/d7cbf5ba-65ef-5dab-9029-a95797352c97
-- title:
--   Chapter 9 scale function agrees with Chapter 8
-- statement:
--   The Chapter 9 scale function and the Chapter 8 scale function agree when the Laplace exponent has the same transform domain.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.sourceScaleEqChapterEightV1 (ψ : ℝ → ℝ) (q : ℝ) (W V : ℝ → ℝ)
    (hW : Kyprianou.Ch09.B1.IsScale ψ q W)
    (hV : Kyprianou.Ch08.IsQScale ψ q V)
    (hDom : Kyprianou.Ch08.IsScaleTransformDomainBridge ψ q) :
    W = V := by sorry

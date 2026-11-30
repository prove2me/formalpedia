-- Prove2me | Theorems.hex_54.hex_f3.Thm_OAI_QuantumTrace_StochasticOverlap_hasSum_row_product
-- name    : OAI.QuantumTrace.StochasticOverlap.hasSum_row_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:05:34.022111+00:00
-- url     : https://prove2.me/theorems/54f37643-9853-42c5-b9c3-de7161543350
-- title:
--   Summing $a_{ij}p_i$ over a doubly stochastic array preserves the sum of $p$
-- statement:
--   Let $I,J$ be index sets and let $a=(a_{ij})_{i\in I,\,j\in J}$ be a real array with $a_{ij}\ge0$, every row summing to one and every column summing to one:
--   $$
--   \sum_{j\in J}a_{ij}=1\ (i\in I),\qquad \sum_{i\in I}a_{ij}=1\ (j\in J).
--   $$
--   If $p:I\to\mathbb{R}$ is a real family whose sum converges (unconditionally) to $s$, then the family $(a_{ij}\,p_i)_{(i,j)\in I\times J}$ also converges (unconditionally) to $s$:
--   $$
--   \sum_{(i,j)\in I\times J}a_{ij}\,p_i=s .
--   $$
--
--   In the development such arrays arise as overlap matrices $a_{ij}=|\langle c_j,b_i\rangle|^2$ of two Hilbert bases. This lemma is the bookkeeping step that lets one distribute a convergent series over such an overlap matrix, for example in the proof of Klein's inequality. Only the row condition is used.
--
--   **Formalization Note** The array is a `StochasticOverlap I J`, which also carries the column condition. Unconditional convergence is `HasSum`; for real families it is equivalent to absolute convergence, and $p$ may take both signs.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/GibbsVariational.lean#L50-L64

import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_75.hex_41.Def_OAI_MathematicalPhysics_Fock_Beam
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_9d.hex_df.Def_OAI_MathematicalPhysics_Fock_Operators
import Definitions.hex_28.hex_a1.Def_OAI_InformationTheory_PhotonNumber_Gibbs
import Definitions.hex_ab.hex_db.Def_OAI_Analysis_TensorLp
import Definitions.hex_15.hex_29.Def_OAI_InformationTheory_PhotonNumber_BeamTrace
import Definitions.hex_71.hex_cc.Def_OAI_InformationTheory_PhotonNumber_Functions
import Definitions.hex_c0.hex_41.Def_OAI_Analysis_DiagonalForms
import Definitions.hex_f0.hex_ab.Def_OAI_InformationTheory_PhotonNumber_ThermalMetric
import Definitions.hex_4f.hex_3d.Def_OAI_InformationTheory_PhotonNumber_BeamForms
import Definitions.hex_e0.hex_49.Def_OAI_InformationTheory_PhotonNumber_Generator
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog
import Definitions.hex_78.hex_04.Def_OAI_InformationTheory_PhotonNumber_Continuity
import Definitions.hex_58.hex_64.Def_OAI_InformationTheory_PhotonNumber_Entropy
import Definitions.hex_db.hex_73.Def_OAI_InformationTheory_PhotonNumber_GibbsVariational

open OAI OAI.QuantumTrace OAI.QuantumTrace.StochasticOverlap
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped BigOperators
open MvPolynomial
open scoped BigOperators ComplexConjugate Classical
open Submodule
open scoped ENNReal
open scoped BigOperators
open Filter Topology
variable {I J : Type*} (a : StochasticOverlap I J)

theorem OAI.QuantumTrace.StochasticOverlap.hasSum_row_product (p : I → ℝ) {s : ℝ} (hp : HasSum p s) :
    HasSum (fun ij : I × J => a.value ij.1 ij.2 * p ij.1) s := by sorry

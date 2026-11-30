-- Prove2me | Theorems.hex_4a.hex_c9.Thm_OAI_NoiselessRegression_subquadratic_memory
-- name    : OAI.NoiselessRegression.subquadratic_memory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T17:39:49.571035+00:00
-- url     : https://prove2.me/theorems/4ac9dd02-2dc4-43b5-8325-07289c5c299e
-- title:
--   Subquadratic memory forces a linear-times-logarithmic number of samples
-- statement:
--   There is $c>0$ such that for every memory budget $M(d)=o(d^2)$, eventually in $d$, every admissible learner with $M(d)$ bits estimating $s\in S^{d-1}$ to angular accuracy $\varepsilon\le\frac1{10}$ with success probability at least $\frac23$, either on average over the sphere or pointwise for every $s$, needs
--   $$
--   T\ge c\,d\log(1/\varepsilon)\ \text{samples}.
--   $$
--
--   In particular the bound applies to every memory budget of order $o(d^2)$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/GaussianRegression/Main.lean#L74-L89

import Mathlib
import Definitions.hex_14.hex_c4.Def_ProjectionMoments
import Definitions.hex_c6.hex_d9.Def_OAI_Probability_GaussianRegression_Model
import Definitions.hex_af.hex_0d.Def_OAI_Probability_GaussianRegression_Nets__ProjectionMoments
import Definitions.hex_2d.hex_2d.Def_OAI_Probability_GaussianRegression_Gram__ProjectionMoments
import Definitions.hex_15.hex_f1.Def_OAI_Probability_GaussianRegression_ReplicaMoments__ProjectionMoments
import Definitions.hex_dd.hex_73.Def_OAI_Probability_GaussianRegression_Smoothing__ProjectionMoments
import Definitions.hex_4c.hex_f6.Def_OAI_Probability_GaussianRegression_Projection__ProjectionMoments
import Definitions.hex_94.hex_84.Def_OAI_Probability_GaussianRegression_Support__ProjectionMoments
import Definitions.hex_2f.hex_2b.Def_OAI_Probability_GaussianRegression_Blocks__ProjectionMoments
import Definitions.hex_b8.hex_1b.Def_OAI_Probability_GaussianRegression_Sphere__ProjectionMoments
import Definitions.hex_2b.hex_d9.Def_OAI_Probability_GaussianRegression_Stream__ProjectionMoments
import Definitions.hex_f6.hex_db.Def_OAI_Probability_GaussianRegression_Caps__ProjectionMoments
import Definitions.hex_bd.hex_56.Def_OAI_Probability_GaussianRegression_Execution__ProjectionMoments
import Definitions.hex_ba.hex_20.Def_OAI_Probability_GaussianRegression_Rotational__ProjectionMoments

open OAI OAI.NoiselessRegression
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology
open InnerProductSpace
open scoped Pointwise
universe u

theorem OAI.NoiselessRegression.subquadratic_memory : SubquadraticMemory.{u} := by sorry

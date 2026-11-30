-- Prove2me | Theorems.hex_60.hex_22.Thm_OAI_WeightedGenerator_negative_quartic_bounded
-- name    : OAI.WeightedGenerator.negative_quartic_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T02:58:11.514977+00:00
-- url     : https://prove2.me/theorems/602216d8-bb17-4a90-95f4-4a003bb1745c
-- title:
--   A quartic with leading coefficient $-4$ is bounded above on $[0,\infty)$
-- statement:
--   For all real numbers $a,b,c,d$ there is a constant $C\in\mathbb{R}$ such that
--   $$-4t^4+a\,t^3+b\,t^2+c\,t+d\le C\qquad\text{for every }t\ge0 .$$
--
--   This elementary bound is used to show that the drift of the regularizing quartic moment under the thermal-noise generator, which is a polynomial of degree four in the photon number with negative leading coefficient, is bounded above uniformly over states.
--
--   **Formalization Note** The proof exhibits the explicit constant $C=S(S^3+S^2+S+1)$ with $S=1+|a|+|b|+|c|+|d|$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/Minimum.lean#L907-L961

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
import Definitions.hex_57.hex_37.Def_OAI_Analysis_Herglotz
import Definitions.hex_9e.hex_0a.Def_OAI_InformationTheory_PhotonNumber_Interpolation
import Definitions.hex_79.hex_14.Def_OAI_InformationTheory_PhotonNumber_SpectralForms
import Definitions.hex_78.hex_be.Def_OAI_InformationTheory_PhotonNumber_Contraction
import Definitions.hex_96.hex_4d.Def_OAI_InformationTheory_PhotonNumber_FiniteVariation
import Definitions.hex_53.hex_08.Def_OAI_InformationTheory_PhotonNumber_PhysicalMinimum
import Definitions.hex_eb.hex_57.Def_OAI_InformationTheory_PhotonNumber_Duality
import Definitions.hex_fa.hex_02.Def_OAI_InformationTheory_PhotonNumber_Minimum

open OAI OAI.WeightedGenerator
open scoped BigOperators

theorem OAI.WeightedGenerator.negative_quartic_bounded (a b c d : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → -4*t^4+a*t^3+b*t^2+c*t+d ≤ C := by sorry

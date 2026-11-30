-- Prove2me | Theorems.hex_ad.hex_1a.Thm_OAI_ThermalRecurrence_unique_thermal_matrix
-- name    : OAI.ThermalRecurrence.unique_thermal_matrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T03:02:19.48627+00:00
-- url     : https://prove2.me/theorems/ad1a6fa1-e363-4ef2-822a-96dc8b575a31
-- title:
--   The thermal balance recurrence has the thermal matrix as its only normalized Hermitian solution
-- statement:
--   Let $n\in\mathbb{N}$ and $r>0$, and let $M:\mathbb{N}^n\times\mathbb{N}^n\to\mathbb{C}$ be a matrix indexed by multi-indices. For $p\in\mathbb{N}^n$ and a mode $j$ write $p-e_j$ for $p$ with its $j$-th entry decreased by one (truncated at $0$). Suppose:
--
--   1. (*thermal balance*) for every mode $j$ and all $p,b\in\mathbb{N}^n$ with $p_j>0$,
--   $$(r+1)\sqrt{p_j}\;M(p,b)=r\sqrt{b_j}\;M(p-e_j,\,b-e_j);$$
--   2. (*Hermitian*) $M(b,p)=\overline{M(p,b)}$ for all $p,b$;
--   3. (*normalized*) $\sum_{p}\operatorname{Re}M(p,p)=1$ (a convergent series).
--
--   Then for all $p,b\in\mathbb{N}^n$
--   $$M(p,b)=\begin{cases}\displaystyle\prod_{j=1}^n\frac1{r+1}\Bigl(\frac r{r+1}\Bigr)^{p_j},&p=b,\\ 0,&p\neq b.\end{cases}$$
--
--   Condition 1 is the number-basis form of the operator identity $(r+1)\,a_jM=r\,Ma_j$ for every mode. The theorem says that the $n$-mode thermal state with mean photon number $r$ per mode is the unique normalized Hermitian matrix satisfying this balance, which is how vanishing defects identify limiting states as thermal.
--
--   **Formalization Note** The balance is `ThermalRecurrence.Balance r M`, where `lower p j` subtracts one in natural numbers; when $b_j=0$ the right side carries the factor $\sqrt0=0$, so the truncation is harmless. The value on the diagonal is `QuantumTrace.thermalWeight n r p`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/PhotonNumber/ThermalLimit.lean#L239-L278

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
import Definitions.hex_8c.hex_69.Def_OAI_InformationTheory_PhotonNumber_ThermalLimit

open OAI OAI.ThermalRecurrence
open scoped BigOperators ComplexConjugate ENNReal Topology
open MeasureTheory
open scoped ComplexConjugate
open scoped BigOperators ComplexConjugate

theorem OAI.ThermalRecurrence.unique_thermal_matrix (n : ℕ) {r : ℝ} (hr : 0 < r)
    {M : (Fin n → ℕ) → (Fin n → ℕ) → ℂ} (hM : Balance r M)
    (hstar : ∀ p b, M b p = conj (M p b))
    (htrace : HasSum (fun p => (M p p).re) 1) (p b : Fin n → ℕ) :
    M p b = if p = b then (QuantumTrace.thermalWeight n r p : ℂ) else 0 := by sorry

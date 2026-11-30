-- Prove2me | Theorems.hex_d1.hex_76.Thm_OAI_LeanBlast_CourtadeKumar_soft_information_identity
-- name    : OAI.LeanBlast.CourtadeKumar.soft_information_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T15:27:54.314137+00:00
-- url     : https://prove2.me/theorems/d176f241-ce3e-442b-8293-933f884834c2
-- title:
--   Mutual information of a soft channel equals the noisy information
-- statement:
--   On the Boolean cube $\{0,1\}^n$ let $\mathbb E$ be the uniform average. Let $h(v)=\log2-\psi(v)$ with $\psi(v)=\frac{1+v}2\log(1+v)+\frac{1-v}2\log(1-v)$, the entropy in nats of a random sign with mean $v$, and $r(s)=\psi^{-1}(s)\operatorname{artanh}\psi^{-1}(s)$. A function $g$ is interior if $-1<g<1$ everywhere, its information is $I(g)=h(\mathbb Eg)-\mathbb Eh(g)$, and its dissipation is $\mathcal D(g)=\sum_i\mathbb E[\operatorname{artanh}(g)\,\partial_ig]$ with $\partial_ig(x)=\frac12(g(x)-g(x^{\oplus i}))$.
--
--   Let $g$ take values in $[-1,1]$ and $\rho\in[-1,1]$. Draw $X$ uniform on the cube, an output bit $B$ with mean $g(X)$ in sign form, and $Y$ a $\rho$-correlated copy of $X$. Then
--   $$
--   I(B;Y)=I(T_\rho g)=h(\mathbb ET_\rho g)-\mathbb E\,h(T_\rho g),
--   $$
--   where $I(B;Y)$ is the mutual information in nats.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/SoftChannel/SoftInformation.lean#L70-L87

import Mathlib
import Definitions.hex_15.hex_06.Def_SoftChannel204
import Definitions.hex_87.hex_8d.Def_OAI_Combinatorics_GotsmanLinial_Model
import Definitions.hex_13.hex_99.Def_OAI_Combinatorics_GotsmanLinial_Statement
import Definitions.hex_83.hex_71.Def_OAI_InformationTheory_BooleanNoise_Model
import Definitions.hex_3a.hex_08.Def_OAI_InformationTheory_BooleanNoise_Basic__SoftChannel204
import Definitions.hex_be.hex_27.Def_OAI_InformationTheory_BooleanNoise_EntropyScalars__SoftChannel204
import Definitions.hex_4a.hex_6a.Def_OAI_InformationTheory_BooleanNoise_CurvatureCertificates__SoftChannel204
import Definitions.hex_f5.hex_89.Def_OAI_InformationTheory_BooleanNoise_InverseScalars__SoftChannel204
import Definitions.hex_4e.hex_9f.Def_OAI_InformationTheory_BooleanNoise_EntropySeries__SoftChannel204
import Definitions.hex_46.hex_20.Def_OAI_InformationTheory_BooleanNoise_EntropyBounds__SoftChannel204
import Definitions.hex_3c.hex_66.Def_OAI_InformationTheory_BooleanNoise_MediumCurvature__SoftChannel204
import Definitions.hex_0d.hex_af.Def_OAI_InformationTheory_BooleanNoise_CurvatureBounds__SoftChannel204
import Definitions.hex_9e.hex_06.Def_OAI_InformationTheory_BooleanNoise_LRegularity__SoftChannel204
import Definitions.hex_9e.hex_fb.Def_OAI_InformationTheory_BooleanNoise_FiniteNoise__SoftChannel204
import Definitions.hex_ad.hex_78.Def_OAI_InformationTheory_BooleanNoise_Rearrangement__SoftChannel204
import Definitions.hex_ed.hex_43.Def_OAI_InformationTheory_BooleanNoise_SemigroupFlow__SoftChannel204
import Definitions.hex_9b.hex_15.Def_OAI_InformationTheory_BooleanNoise_CubeSplits__SoftChannel204
import Definitions.hex_4e.hex_9e.Def_OAI_InformationTheory_BooleanNoise_PairEntropy__SoftChannel204
import Definitions.hex_f3.hex_38.Def_OAI_InformationTheory_BooleanNoise_LambdaScalars__SoftChannel204
import Definitions.hex_23.hex_ef.Def_OAI_InformationTheory_BooleanNoise_JensenGaps__SoftChannel204
import Definitions.hex_78.hex_ea.Def_OAI_InformationTheory_BooleanNoise_CubeVariance__SoftChannel204
import Definitions.hex_f4.hex_90.Def_OAI_InformationTheory_BooleanNoise_NormalizedPair__SoftChannel204
import Definitions.hex_b9.hex_34.Def_OAI_InformationTheory_BooleanNoise_PerspectiveLogTrapezoid__SoftChannel204
import Definitions.hex_c6.hex_77.Def_OAI_InformationTheory_BooleanNoise_PerspectiveCalculus__SoftChannel204
import Definitions.hex_36.hex_e6.Def_OAI_InformationTheory_BooleanNoise_PerspectiveInequality__SoftChannel204
import Definitions.hex_c5.hex_68.Def_OAI_InformationTheory_BooleanNoise_Comparison__SoftChannel204
import Definitions.hex_5f.hex_f5.Def_OAI_InformationTheory_BooleanNoise_Statement__SoftChannel204
import Definitions.hex_b5.hex_f5.Def_OAI_InformationTheory_BooleanNoise_FiniteDistribution__SoftChannel204
import Definitions.hex_60.hex_66.Def_OAI_InformationTheory_BooleanNoise_Attainment__SoftChannel204
import Definitions.hex_0f.hex_a8.Def_OAI_InformationTheory_SoftChannel_Canonical
import Definitions.hex_c4.hex_47.Def_OAI_InformationTheory_SoftChannel_Thinning
import Definitions.hex_fb.hex_09.Def_OAI_InformationTheory_SoftChannel_Payment
import Definitions.hex_ac.hex_9e.Def_OAI_InformationTheory_SoftChannel_HighReserve
import Definitions.hex_af.hex_0d.Def_OAI_InformationTheory_SoftChannel_RateSlope
import Definitions.hex_b8.hex_69.Def_OAI_InformationTheory_SoftChannel_Wall
import Definitions.hex_53.hex_d8.Def_OAI_InformationTheory_SoftChannel_Contraction
import Definitions.hex_be.hex_da.Def_OAI_InformationTheory_SoftChannel_SoftInformation

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open Set Filter
open scoped BigOperators Topology
universe u v

theorem OAI.LeanBlast.CourtadeKumar.soft_information_identity {n : ℕ} (g : Cube n → ℝ) (hg : IsClosedSoft g)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1) 1) :
    mutualInformationNat (softJointNat ρ g)=informationDeficit (noiseOperator ρ g) := by sorry

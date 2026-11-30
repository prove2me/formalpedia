-- Prove2me | Theorems.hex_da.hex_69.Thm_OAI_LeanBlast_CourtadeKumar_noiseOperator_signProbability
-- name    : OAI.LeanBlast.CourtadeKumar.noiseOperator_signProbability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T15:01:18.7104+00:00
-- url     : https://prove2.me/theorems/da6900a0-328a-4b2a-8a37-ed459a903e4d
-- title:
--   Noise commutes with sign probabilities
-- statement:
--   On the Boolean cube $\{0,1\}^n$, $\mathbb Eg=2^{-n}\sum_xg(x)$ is the uniform average and $T_u$ is the noise operator with kernel $K_u(x,y)=\prod_i\frac{1\pm u}2$, with the sign $+$ when $x_i=y_i$. The sign law with mean $v$ gives the bit $b$ probability $p_v(b)=\frac{1+v}2$ if $b$ is true and $\frac{1-v}2$ otherwise.
--
--   For every soft function $g$, correlation $u$, bit $b$ and point $x$,
--   $$
--   T_u\bigl(p_{g(\cdot)}(b)\bigr)(x)=p_{T_ug(x)}(b).
--   $$
--
--   So the output bit of a soft channel followed by noise has the sign law of the noised function.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/InformationTheory/BooleanNoise/FiniteDistribution.lean#L25-L40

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

open OAI OAI.LeanBlast OAI.LeanBlast.CourtadeKumar
open scoped BigOperators
variable {n : ℕ}

theorem OAI.LeanBlast.CourtadeKumar.noiseOperator_signProbability (u : ℝ) (g : Cube n → ℝ) (b : Bool) (x : Cube n) :
    noiseOperator u (fun y => signProbability (g y) b) x =
      signProbability (noiseOperator u g x) b := by sorry

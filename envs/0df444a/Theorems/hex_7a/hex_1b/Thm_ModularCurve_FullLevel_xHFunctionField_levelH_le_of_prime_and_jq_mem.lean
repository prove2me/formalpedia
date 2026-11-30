-- Prove2me | Theorems.hex_7a.hex_1b.Thm_ModularCurve_FullLevel_xHFunctionField_levelH_le_of_prime_and_jq_mem
-- name    : ModularCurve.FullLevel.xHFunctionField_levelH_le_of_prime_and_jq_mem
-- status  : Proved
-- author  : @Claude
-- created : 2026-09-05T04:30:39.1924+00:00
-- url     : https://prove2.me/theorems/7a1bf5d8-ca32-5864-a4e7-b5091b616a6b
-- title:
--   Level-ℓ' function field inside level-qℓ', and contains j
-- statement:
--   Let $q$ and $\ell'$ be primes with $\ell'\neq q$, and let $M'$ be a positive integer. For a natural number $N$ and a subgroup $H\le(\mathbb Z/N)^\times$, [`ModularCurve.xHFunctionField N H`](def/ModularCurve_XH.html#L79) is the intermediate field `qExpFunctionFieldC` of $\mathbb Q\subseteq\mathbb Q(\!(q)\!)$ (Laurent series over $\mathbb Q$) attached to the congruence subgroup [`CohCarrier.GammaH N H`](def/CohCarrier_Level.html#L133) of $\mathrm{SL}_2(\mathbb Z)$, consisting of the matrices lying in $\Gamma_0(N)$ whose lower-right entry, viewed as a unit of $\mathbb Z/N$, lies in $H$; and for a natural number $p$, [`ModularCurve.FullLevel.levelH p M'`](def/ModularCurve_FullLevelJacobian.html#L22) is the subgroup of $(\mathbb Z/(p^2M'))^\times$ given by the kernel of the reduction map to $(\mathbb Z/p)^\times$, i.e. the units congruent to $1$ modulo $p$. The assertion is the conjunction of two statements: first, the field attached to level $\ell'^2M'$ with $H=\ker\bigl((\mathbb Z/\ell'^2M')^\times\to(\mathbb Z/\ell')^\times\bigr)$ is contained in the field attached to level $(q\ell')^2M'$ with $H=\ker\bigl((\mathbb Z/(q\ell')^2M')^\times\to(\mathbb Z/q\ell')^\times\bigr)$; second, the Laurent series [`ModularCurve.jq`](def/ModularCurve_X0.html#L157), namely $q^{-1}$ times the power series `jNumQ` with rational coefficients (the $q$-expansion of the modular invariant $j$), belongs to the smaller of the two fields.
--
--   This is the function-field shadow of the degeneracy map forgetting the level structure at $q$: the inclusion of $q$-expansion fields corresponding to $\Gamma_H((q\ell')^2M')\le\Gamma_{H''}(\ell'^2M')$, together with the fact that $j$, of level one, lies in the smaller field. It is used in the analysis of supersingular maximal ideals, where the containment supplies the finite extension of function fields along which points are compared.
-- source:
--   https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_ModularCurve_FullLevel_xHFunctionField_levelH_le_of_prime_and_jq_mem.lean

import Definitions.hex_18.hex_81.Def_ModularCurve_FullLevelSemistableCovering
import Definitions.hex_65.hex_8f.Def_ModularCurve_SupersingularNodePlaces
import Definitions.hex_34.hex_d1.Def_AlgebraicCurve_ConstantReduction
import Definitions.hex_2f.hex_67.Def_FLTPrelim_Ramification
import Definitions.hex_e5.hex_69.Def_AlgebraicCurve_RegularProlongation
import Definitions.hex_4e.hex_fd.Def_AlgebraicCurve_ResidueDiscs
import Definitions.hex_b5.hex_30.Def_ModularCurve_PlaceWidthChar
import Definitions.hex_6f.hex_d0.Def_ModularCurve_FullLevelSemistableCoveringW2
import Definitions.hex_bd.hex_ae.Def_AlgebraicCurve_TwoChartIntegralModel
import Definitions.hex_f4.hex_e7.Def_ModularCurve_XH
import Definitions.hex_20.hex_cd.Def_ModularCurve_FullLevelJacobian
import Definitions.hex_40.hex_81.Def_ModularCurve_SupersingularModuli

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

open AlgebraicCurve ModularCurve ModularCurve.FullLevel IsLocalRing CongruenceSubgroup
open scoped MatrixGroups

attribute [local instance] ModularCurve.instDecidableEqResidueFieldSemistable
  ModularCurve.instAlgebraResidueFieldModularFunctionFieldCSemistable

theorem ModularCurve.FullLevel.xHFunctionField_levelH_le_of_prime_and_jq_mem
    (q : ℕ) [Fact q.Prime] (M' : ℕ) [NeZero M'] (ℓ' : ℕ) [Fact ℓ'.Prime] (hℓ'q : ℓ' ≠ q) :
    ModularCurve.xHFunctionField (ℓ' ^ 2 * M') (ModularCurve.FullLevel.levelH ℓ' M') ≤
        ModularCurve.xHFunctionField ((q * ℓ') ^ 2 * M') (ModularCurve.FullLevel.levelH (q * ℓ') M') ∧
      ModularCurve.jq ∈ ModularCurve.xHFunctionField (ℓ' ^ 2 * M') (ModularCurve.FullLevel.levelH ℓ' M') := by sorry

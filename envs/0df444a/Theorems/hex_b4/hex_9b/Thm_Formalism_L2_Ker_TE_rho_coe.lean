-- Prove2me | Theorems.hex_b4.hex_9b.Thm_Formalism_L2_Ker_TE_rho_coe
-- name    : Formalism.L2.Ker.TE.rho_coe
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:37:55.374488+00:00
-- url     : https://prove2.me/theorems/b49b5285-5185-50e3-adac-8a1ae9e472bc
-- title:
--   TE: rho coe
-- statement:
--   The TE construction uses the rho coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L38-L52

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Ker.TE
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K : Type} [Field K] {ι : Type} [Fintype ι] (emb : ι → E →+* K)

theorem Formalism.L2.Ker.TE.rho_coe (lam : ι → DomWeight n) (γ : UF E n) (v : DIV.VV K lam) :
    ((((rhoVr emb lam).comp (ufGL E n)) γ v : DIV.VV K lam) : Pol K ι n) =
      (∏ τ, (emb τ ((LinearEquiv.det γ.1 : Eˣ) : E)) ^ (-(lam τ).detShift)) • Formalism.GradedWeylDivisibility.blockAct K (matT emb γ⁻¹) (v : Pol K ι n) := by sorry

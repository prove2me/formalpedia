-- Prove2me | Theorems.hex_7e.hex_0b.Thm_Formalism_L2_Ker_TE_det_matT
-- name    : Formalism.L2.Ker.TE.det_matT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:35:17.814703+00:00
-- url     : https://prove2.me/theorems/7e0bcdd2-8cb8-5f0c-9776-b2777a3b7f7a
-- title:
--   TE: det mat T
-- statement:
--   The TE construction uses the det mat T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L29-L31

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem Formalism.L2.Ker.TE.det_matT (γ : UF E n) (τ : ι) : (matT emb γ τ).det = emb τ ((LinearEquiv.det γ.1 : Eˣ) : E) := by sorry

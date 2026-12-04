-- Prove2me | Theorems.hex_57.hex_ae.Thm_Formalism_L2_Ker_TE_det_ufGL
-- name    : Formalism.L2.Ker.TE.det_ufGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:59.761161+00:00
-- url     : https://prove2.me/theorems/57aed1e8-4a7c-5c25-af02-c7198419989a
-- title:
--   TE: det uf GL
-- statement:
--   The TE construction uses the det uf GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L21-L23

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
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

theorem Formalism.L2.Ker.TE.det_ufGL (γ : UF E n) : ((ufGL E n γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).det = ((LinearEquiv.det γ.1 : Eˣ) : E) := by sorry

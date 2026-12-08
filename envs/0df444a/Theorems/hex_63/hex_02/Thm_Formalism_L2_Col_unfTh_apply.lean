-- Prove2me | Theorems.hex_63.hex_02.Thm_Formalism_L2_Col_unfTh_apply
-- name    : Formalism.L2.Col.unfTh_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:41:14.877504+00:00
-- url     : https://prove2.me/theorems/63025425-141e-5257-b45d-84a1827dbcd4
-- title:
--   Col: unf Th apply
-- statement:
--   The Col construction uses the unf Th apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainUnfOne.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainUnfOne.lean#L44-L48

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields}

theorem Formalism.L2.Col.unfTh_apply (σ₀ : X.K →+* ℂ) (cD : X.Tau → ℂ) {a b : ℕ} (Θ : VCx X.Tau a b → ℂ) (Q : Pol ℂ X.Tau a) (y' : FrS X σ₀ b) :
    unfTh σ₀ cD Θ (polFn σ₀ a Q) y' =
      ∑ α ∈ (polDx cD (fun x : X.Tau × Fin b × Fin b => y'.1 x.1 x.2.1 x.2.2) Q).support,
        coeff α (polDx cD (fun x : X.Tau × Fin b × Fin b => y'.1 x.1 x.2.1 x.2.2) Q) * derivAt0 Θ α := by sorry

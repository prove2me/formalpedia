-- Prove2me | Theorems.hex_93.hex_89.Thm_Formalism_L2_KerInert_MMOnb_isLocONB_of_orthonormal
-- name    : Formalism.L2.KerInert.MMOnb.isLocONB_of_orthonormal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:20:12.915346+00:00
-- url     : https://prove2.me/theorems/93897b38-31a3-5473-9f24-da05c9098ae2
-- title:
--   MMOnb: is Loc ONB of orthonormal
-- statement:
--   The MMOnb construction uses the is Loc ONB of orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L65-L95

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}

theorem Formalism.L2.KerInert.MMOnb.isLocONB_of_orthonormal (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' r : ℕ}
    (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)) (σ : ℂ_[p] →+* ℂ_[p])
    (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (hb : LocBasis D p Y b) (ho : Orthonormal D b) :
    IsLocONB D p lam Y σ (fun i k => lamC lam (embT D k.1 (b i k.2.1 k.2.2))) := by sorry

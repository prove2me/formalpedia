-- Prove2me | Theorems.hex_d6.hex_8b.Thm_P2M_Formalism_L2_Ker_TE_ufGL_apply__6be95c394e08
-- name    : P2M_Formalism_L2_Ker_TE_ufGL_apply__6be95c394e08
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:00:21.64408+00:00
-- url     : https://prove2.me/theorems/d68bc26c-9606-54c3-9d5a-ee626f355c73
-- title:
--   P2 M Formalism L2 Ker TE uf GL apply  6be95c394e08: P2 M Formalism L2 Ker TE uf GL apply  6be95c394e08
-- statement:
--   The P2 M Formalism L2 Ker TE uf GL apply  6be95c394e08 construction uses the P2 M Formalism L2 Ker TE uf GL apply  6be95c394e08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThIndEqAmbOfOf.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThIndEqAmbOfOf.lean#L18-L20

import Mathlib
import Definitions.hex_b5.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOf
import Definitions.hex_72.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Outright
import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_d5.hex_51.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThIndEqAmbOfOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem P2M_Formalism_L2_Ker_TE_ufGL_apply__6be95c394e08 (γ : UF E n) (i j : Fin n) : ((ufGL E n γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) i j = γ.1 (Pi.single j 1) i := by sorry

alias «Formalism».«L2».«Ker».«TE».«ufGL_apply'» := P2M_Formalism_L2_Ker_TE_ufGL_apply__6be95c394e08

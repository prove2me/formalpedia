-- Prove2me | Theorems.hex_a6.hex_f4.Thm_P2M_Formalism_L2_Ker_TE_map_jetMap__4f1182674ee7
-- name    : P2M_Formalism_L2_Ker_TE_map_jetMap__4f1182674ee7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T05:35:04.669219+00:00
-- url     : https://prove2.me/theorems/a6f441ca-8db2-53ad-9917-c85f3c503323
-- title:
--   P2 M Formalism L2 Ker TE map jet Map  4f1182674ee7: P2 M Formalism L2 Ker TE map jet Map  4f1182674ee7
-- statement:
--   The P2 M Formalism L2 Ker TE map jet Map  4f1182674ee7 construction uses the P2 M Formalism L2 Ker TE map jet Map  4f1182674ee7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPAmbOfTiesD.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPAmbOfTiesD.lean#L20-L24

import Mathlib
import Definitions.hex_53.hex_d9.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOfTies
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_4e.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOfTiesD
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
open Formalism.L2.Ker.TE
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem P2M_Formalism_L2_Ker_TE_map_jetMap__4f1182674ee7 {L : Type} [Field L] (σ : K →+* L) (J : (DVar ι a b →₀ ℕ) → K) (n : ι → ℕ) (P : Pol K ι a) :
    MvPolynomial.map σ (jetMap J n P) = jetMap (fun m => σ (J m)) n (MvPolynomial.map σ P) := by sorry

alias «Formalism».«L2».«Ker».«TE».«map_jetMap'» := P2M_Formalism_L2_Ker_TE_map_jetMap__4f1182674ee7

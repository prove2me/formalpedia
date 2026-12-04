-- Prove2me | Theorems.hex_77.hex_75.Thm_Formalism_L2_G_RelativeIndexFlags_Core_core_intSpanG_smul
-- name    : Formalism.L2.G.RelativeIndexFlags.Core.core_intSpanG_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:15:22.587491+00:00
-- url     : https://prove2.me/theorems/77755f6e-70cb-5bd9-a416-45c6f9146c71
-- title:
--   Core: core int Span G smul
-- statement:
--   The Core construction uses the core int Span G smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean#L66-L76

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags

theorem Formalism.L2.G.RelativeIndexFlags.Core.core_intSpanG_smul {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL] (embLL : LL →+* ℂ) (R0 : Subring LL)
    (lam : Tau → DomWeight n) (a : LL) (ha : a ∈ R0) {Pp : MvPolynomial (Tau × Fin n × Fin n) ℂ}
    (hP : Pp ∈ IntSpanG embLL R0 lam) : embLL a • Pp ∈ IntSpanG embLL R0 lam := by sorry

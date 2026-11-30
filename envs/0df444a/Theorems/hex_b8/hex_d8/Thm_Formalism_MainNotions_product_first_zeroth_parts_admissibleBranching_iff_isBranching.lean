-- Prove2me | Theorems.hex_b8.hex_d8.Thm_Formalism_MainNotions_product_first_zeroth_parts_admissibleBranching_iff_isBranching
-- name    : Formalism.MainNotions.product_first_zeroth_parts.admissibleBranching_iff_isBranching
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:27.806526+00:00
-- url     : https://prove2.me/theorems/b8d87701-5226-5ac0-b341-42be2090f869
-- title:
--   product first zeroth parts: admissible Branching iff is Branching
-- statement:
--   The product first zeroth parts construction uses the admissible Branching iff is Branching property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L2150-L2155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L2150-L2155

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
variable (D u)
variable {D u}
open Formalism.MainNotions.PrimeDegreeVariant

theorem Formalism.MainNotions.product_first_zeroth_parts.admissibleBranching_iff_isBranching {D : D7} {u : D.what₂.Word} (P : Pend D u) :
    ArchimedeanSignatureMatching P ↔ ∀ τ, IsBr (Nm_succ D.R) ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ) (P.br τ) := by sorry

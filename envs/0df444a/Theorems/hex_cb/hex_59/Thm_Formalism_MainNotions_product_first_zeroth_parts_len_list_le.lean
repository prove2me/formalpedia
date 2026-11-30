-- Prove2me | Theorems.hex_cb.hex_59.Thm_Formalism_MainNotions_product_first_zeroth_parts_len_list_le
-- name    : Formalism.MainNotions.product_first_zeroth_parts.len_list_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:11.001463+00:00
-- url     : https://prove2.me/theorems/cb59a93c-0811-57b7-b89b-83b638c3edd1
-- title:
--   product first zeroth parts: len list le
-- statement:
--   The product first zeroth parts construction uses the len list le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1628-L1642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1628-L1642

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

theorem Formalism.MainNotions.product_first_zeroth_parts.len_list_le {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] (A : Submodule R M)
    (g : ι → (M →ₗ[R] M)) (l : List ι) (hg : ∀ v ∈ l, A.map (g v) ≤ A) :
    A.map (l.foldr (fun v G => (g v).comp G) LinearMap.id) ≤ A ∧
    Module.length R (A ⧸ (A.map (l.foldr (fun v G => (g v).comp G) LinearMap.id)).comap A.subtype) ≤
      (l.map (fun v => Module.length R (A ⧸ (A.map (g v)).comap A.subtype))).sum := by sorry

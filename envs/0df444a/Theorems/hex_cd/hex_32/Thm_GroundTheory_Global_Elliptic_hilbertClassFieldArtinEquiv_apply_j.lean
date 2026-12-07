-- Prove2me | Theorems.hex_cd.hex_32.Thm_GroundTheory_Global_Elliptic_hilbertClassFieldArtinEquiv_apply_j
-- name    : GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:34.82927+00:00
-- url     : https://prove2.me/theorems/cd32713a-5555-5c21-9451-9e59b31770a7
-- title:
--   Elliptic: hilbert Class Field Artin Equiv apply j
-- statement:
--   The Elliptic construction uses the hilbert Class Field Artin Equiv apply j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L74-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/HilbertClassField.lean#L74-L85

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]

theorem GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j (a : ClassGroup (𝓞 K)) (y : ELL K) :
    ((hilbertClassFieldArtinEquiv K ℂ a ⟨ELL.j y, j_mem_hilbertClassField hK y⟩ :
        hilbertClassField K ℂ) : ℂ) =
      ELL.j ((ellMulAction (algebraMap K ℂ) hK).smul a y) := by sorry

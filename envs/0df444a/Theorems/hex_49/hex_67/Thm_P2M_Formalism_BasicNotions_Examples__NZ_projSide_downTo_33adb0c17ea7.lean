-- Prove2me | Theorems.hex_49.hex_67.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projSide_downTo_33adb0c17ea7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_projSide_downTo_33adb0c17ea7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:56:58.554652+00:00
-- url     : https://prove2.me/theorems/4967ba77-8db1-542d-b9e9-853b2cf8ba23
-- title:
--   P2 M Formalism Basic Notions Examples  NZ proj Side down To 33adb0c17ea7: P2 M Formalism Basic Notions Examples  NZ proj Side down To 33adb0c17ea7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ proj Side down To 33adb0c17ea7 construction uses the P2 M Formalism Basic Notions Examples  NZ proj Side down To 33adb0c17ea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean#L38-L43

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)

theorem P2M_Formalism_BasicNotions_Examples__NZ_projSide_downTo_33adb0c17ea7 (μ) (k : ℕ) : (PS).downTo μ (k + 1) = prB b a (hn.trans h1) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«projSide_downTo» := P2M_Formalism_BasicNotions_Examples__NZ_projSide_downTo_33adb0c17ea7

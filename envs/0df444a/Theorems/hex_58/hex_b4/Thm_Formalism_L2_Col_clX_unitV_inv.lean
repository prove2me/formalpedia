-- Prove2me | Theorems.hex_58.hex_b4.Thm_Formalism_L2_Col_clX_unitV_inv
-- name    : Formalism.L2.Col.clX_unitV_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:21:55.022231+00:00
-- url     : https://prove2.me/theorems/58b4e120-daab-54ba-b48e-93e6ccafc874
-- title:
--   Col: cl X unit V inv
-- statement:
--   The Col construction uses the cl X unit V inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXi.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXi.lean#L35-L40

import Definitions.hex_ca.hex_75.Def_Formalism_LocalToGlobal_Columns_ChainLawLev
import Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]

theorem Formalism.L2.Col.clX_unitV_inv (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {a : E} (hu : IntAt P a) (hu' : IntAt P a⁻¹) (h0 : a ≠ 0) :
    LocE.unitV χ a⁻¹ = (LocE.unitV χ a)⁻¹ := by sorry

-- Prove2me | Theorems.hex_d2.hex_52.Thm_GlobalTheory_KerJ_CharModel_mtType_of_mtIs
-- name    : GlobalTheory.KerJ.CharModel.mtType_of_mtIs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:26:41.545565+00:00
-- url     : https://prove2.me/theorems/d25257d1-3a03-57e4-bbab-56907b6eaffb
-- title:
--   Char Model: mt Type of mt Is
-- statement:
--   The Char Model construction uses the mt Type of mt Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelCharactersEqReference.lean#L93-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelCharactersEqReference.lean#L93-L133

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Theorems.hex_77.hex_39.Thm_GlobalTheory_Mem_Chr_finPartI_eq_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharModel
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (finPartI finPartI_eq_self unitIdl)
variable {D : D7} {C : CharFrame D} (Dt : DtTied D C) {nch : NChoice D} (Tp : TupTied D C nch)

theorem GlobalTheory.KerJ.CharModel.mtType_of_mtIs {μ : D.what₂.Tup} {mt : ℕ → D.Dt →* ℂˣ} (h : MtIs Dt Tp μ mt) (u : D.what₂.Word) : MtType u mt := by sorry

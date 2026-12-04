-- Prove2me | Theorems.hex_a5.hex_cb.Thm_GlobalTheory_KerJ_CharModel_exists_mtIs_iff
-- name    : GlobalTheory.KerJ.CharModel.exists_mtIs_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:39:44.611508+00:00
-- url     : https://prove2.me/theorems/a5cb33be-39c4-5bb9-8199-13090eb4e384
-- title:
--   Char Model: exists mt Is iff
-- statement:
--   The Char Model construction uses the exists mt Is iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelCharactersEqReference.lean#L63-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelCharactersEqReference.lean#L63-L80

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem GlobalTheory.KerJ.CharModel.exists_mtIs_iff (hm : 0 < D.R.m) (μ : D.what₂.Tup) :
    (∃ mt, MtIs Dt Tp μ mt) ↔ ∀ a, Dt.eDt a = 1 → (Tp.xi μ).1 (finPartI D.host.E a) = 1 := by sorry

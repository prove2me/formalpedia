-- Prove2me | Theorems.hex_62.hex_bc.Thm_GlobalTheory_HolDict_PrincLevChar_castDict_apply
-- name    : GlobalTheory.HolDict.PrincLevChar.castDict_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:52:56.835119+00:00
-- url     : https://prove2.me/theorems/62bc2167-d014-5112-ad5c-be7edb7157a0
-- title:
--   Princ Lev Char: cast Dict apply
-- statement:
--   The Princ Lev Char construction uses the cast Dict apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryCharEqOneOnPrincipalLevel.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryCharEqOneOnPrincipalLevel.lean#L11-L14

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_ae.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryCharacterTrivialOnPrincipalLevelStatement
import Definitions.hex_8f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpenStatement
import Definitions.hex_ba.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryCharEqOneOnPrincipalLevel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.PrincLevChar

theorem GlobalTheory.HolDict.PrincLevChar.castDict_apply {D : D7} {Y : Type} {V W : HSp D} (hV : V = W) (μ : GA D V → Y) (k : GA D W) :
    castDict hV μ k = μ (cast (congrArg (GA D) hV.symm) k) := by sorry

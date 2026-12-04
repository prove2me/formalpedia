-- Prove2me | Theorems.hex_c5.hex_eb.Thm_P2M_GlobalTheory_HolRead_ToHol_archM_mul__13ce2af2a1e3
-- name    : P2M_GlobalTheory_HolRead_ToHol_archM_mul__13ce2af2a1e3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:26.926972+00:00
-- url     : https://prove2.me/theorems/c5ebcc2a-2822-5f96-bfdb-3a9c8fccb33f
-- title:
--   P2 M Global Theory Hol Read To Hol arch M mul  13ce2af2a1e3: P2 M Global Theory Hol Read To Hol arch M mul  13ce2af2a1e3
-- statement:
--   The P2 M Global Theory Hol Read To Hol arch M mul  13ce2af2a1e3 construction uses the P2 M Global Theory Hol Read To Hol arch M mul  13ce2af2a1e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterExpansionWeightCompat.lean#L51-L54

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansionStatement
import Definitions.hex_eb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSectionInSpanOfGapStatement
import Definitions.hex_ba.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicExpansionInDictionaryStatement
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterExpansionWeightCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.ToHol

theorem P2M_GlobalTheory_HolRead_ToHol_archM_mul__13ce2af2a1e3 {D : D7} (V : HSp D) (θ : Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ) (a b : GA D V) :
    archM V θ (a * b) = archM V θ a * archM V θ b := by sorry

alias «GlobalTheory».«HolRead».«ToHol».«archM_mul'» := P2M_GlobalTheory_HolRead_ToHol_archM_mul__13ce2af2a1e3

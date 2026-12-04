-- Prove2me | Theorems.hex_d7.hex_69.Thm_GlobalTheory_CompanionTheory_LocHecke_fin_translate
-- name    : GlobalTheory.CompanionTheory.LocHecke.fin_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:22.523967+00:00
-- url     : https://prove2.me/theorems/d76984c0-59c3-5825-b71c-fa885d2f5a5f
-- title:
--   Loc Hecke: fin translate
-- statement:
--   The Loc Hecke construction uses the fin translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L107-L110

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
variable {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.CompanionTheory.LocHecke.fin_translate {K' : Subgroup G} (ho : IsOpen (K' : Set G)) {f : G → ℂ} (hf : HasCompactSupport f) (g : G) :
    {q : G ⧸ K' | f (g * q.out) ≠ 0}.Finite := by sorry

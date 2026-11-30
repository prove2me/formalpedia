-- Prove2me | Theorems.hex_51.hex_ec.Thm_GlobalTheory_DefiniteClassFinite_back_fwd
-- name    : GlobalTheory.DefiniteClassFinite.back_fwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:15:30.866655+00:00
-- url     : https://prove2.me/theorems/51ec427d-42d9-5326-8bd6-4c0ee49bf047
-- title:
--   Definite Class Finite: back fwd
-- statement:
--   The Definite Class Finite construction uses the back fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDoubleCosetsDefiniteUnitaryMaximalLevel.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDoubleCosetsDefiniteUnitaryMaximalLevel.lean#L86-L88

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefiniteClassFinite
variable (L : Type) [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.DefiniteClassFinite.back_fwd (n : ℕ) (g : Formalism.AUTREP.GAf L n) : back L n (fwd L n g) = g := by sorry

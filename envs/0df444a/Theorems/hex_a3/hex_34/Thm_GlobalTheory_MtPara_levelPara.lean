-- Prove2me | Theorems.hex_a3.hex_34.Thm_GlobalTheory_MtPara_levelPara
-- name    : GlobalTheory.MtPara.levelPara
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:36:36.241183+00:00
-- url     : https://prove2.me/theorems/a3347283-8ae5-5978-91fd-3a5605e42215
-- title:
--   Mt Para: level Para
-- statement:
--   The Mt Para construction uses the level Para property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedLevelEqParahoricWithTupleCharacter.lean#L15-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedLevelEqParahoricWithTupleCharacter.lean#L15-L124

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponentStatement
import Definitions.hex_32.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionCompletionBlockTriLowerBlockDetStatement
import Definitions.hex_46.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitTwistPlaceOverProductCharacterRamifieStatement
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeAndTwistPlacesOverOtherThanSplitStatement
import Definitions.hex_03.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedLevelEqParahoricWithTupleCharacter
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtPara

theorem GlobalTheory.MtPara.levelPara : ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T), L.Is μ0 → (∀ PP, PP ∈ L.Pg ↔ ∃ k v, PP = D.naut.plGw k v) → ∀ (i : Fin D.R.m) (t : T) (hr : D.R.r ≤ D.R.nV) (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) ℂ), ∀ v ∈ qPl D (L.C.mu0 i * L.xiH t), ∃ (s : ReciprocityTheory.Aut.SplitPlace D.host.E) (ξ : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ →* ℂˣ), s.v = v ∧ NG.IsCompAt (L.C.mu0 i * L.xiH t) s ξ ∧ NG.LevelPara (stdJ (datV D D.R.nV hr L.Pg (L.Q t) (P0 L.Pg D.R.r ψ) (L.chi ((i : ℕ) + 1)) (L.xiR t))) (stdX (datV D D.R.nV hr L.Pg (L.Q t) (P0 L.Pg D.R.r ψ) (L.chi ((i : ℕ) + 1)) (L.xiR t))) s D.R.r ξ := by sorry

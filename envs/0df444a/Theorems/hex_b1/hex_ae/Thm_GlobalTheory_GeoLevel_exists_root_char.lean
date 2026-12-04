-- Prove2me | Theorems.hex_b1.hex_ae.Thm_GlobalTheory_GeoLevel_exists_root_char
-- name    : GlobalTheory.GeoLevel.exists_root_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:56:09.493099+00:00
-- url     : https://prove2.me/theorems/b1aeaea1-7330-53ef-85b7-4bad9ddaff2f
-- title:
--   Geo Level: exists root char
-- statement:
--   The Geo Level construction uses the exists root char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L347-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetReducedBlockEqResidueDet.lean#L347-L369

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
set_option maxHeartbeats 400000

theorem GlobalTheory.GeoLevel.exists_root_char {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank} (hr : L.r = V.rank)
    {g₀ : G0 L.Pg L.r} {k : GA D V} (hk : IsLevelLift V β L g₀ k) {c : (AE D)ˣ →* Circle} {χ : HChar D.host.E} (hc : ChrEq c χ)
    (ht : ∀ P, χ.TameAt P) (m : ℕ) (hun : ∀ P : Pl D.host.E, (m : 𝓞 D.host.E) ∉ P.asIdeal → χ.UnrAt P)
    (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ) (hres : ∀ P ∈ L.Pg, IsRes χ P (ch P)) (a b s s' : 𝓞 D.host.E)
    (hb : (b : D.host.E) = star (a : D.host.E)) (hs : a + b = 1 + m * s) (hs' : a * b = m * s')
    (hin : ∀ P ∈ L.Pg, a ∈ P.asIdeal ∧ (m : 𝓞 D.host.E) ∈ P.asIdeal)
    (hout : ∀ P ∉ L.Pg, (m : 𝓞 D.host.E) ∈ P.asIdeal → b ∈ P.asIdeal) :
    ∃ x, FinUnit x ∧ IsDetRoot V k x ∧
      ((c x : Circle) : ℂ) = ∏ P : L.Pg, ((ch P.1 (Matrix.GeneralLinearGroup.det (g₀ P)) : ℂˣ) : ℂ) := by sorry

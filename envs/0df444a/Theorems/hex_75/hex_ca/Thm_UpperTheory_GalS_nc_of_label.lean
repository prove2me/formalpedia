-- Prove2me | Theorems.hex_75.hex_ca.Thm_UpperTheory_GalS_nc_of_label
-- name    : UpperTheory.GalS.nc_of_label
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:44.301355+00:00
-- url     : https://prove2.me/theorems/75ca2538-d983-5c09-9c04-ecd20becab65
-- title:
--   Gal S: nc of label
-- statement:
--   The Gal S construction uses the nc of label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L92-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/CardRootsBar.lean#L92-L144

import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueCoprimeConjugation
import Definitions.hex_a4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdmissibleBranchingIffIsBranching
import Definitions.hex_80.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeLocalGlobal
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeParameterSquarefree
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_1e.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CardRootsBar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.nc_of_label {D : D7} (P : PairedCharacterCondition.Pend D) (hDZ : PairedCharacterCondition.admDZ P) (h1 : SumRepresentations.adm1 D) (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k)
    (PI : D.naut.AV i) (τ : (P.lz k).Irr D.R.r) (hτ : τ ∈ P.kty i PI k v) (hsq : Squarefree ((P.lz k).lab τ))
    (hroot : ∀ u : (ZMod (D.host.g k))ˣ, u = PairedCharacterCondition.chiJ D i k v ∨ u = (PairedCharacterCondition.chiJ D i k v)⁻¹ →
      ¬ ((P.lz k).lab τ).IsRoot (u : ZMod (D.host.g k)))
    (w : PlE D.host) (hw : w = D.naut.plGw k v ∨ IsConjPl D.host (D.naut.plGw k v) w) :
    Nc D.nd D.naut (D.naut.locV i PI w) := by sorry

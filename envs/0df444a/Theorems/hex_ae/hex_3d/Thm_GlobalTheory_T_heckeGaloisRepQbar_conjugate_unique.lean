-- Prove2me | Theorems.hex_ae.hex_3d.Thm_GlobalTheory_T_heckeGaloisRepQbar_conjugate_unique
-- name    : GlobalTheory.T.heckeGaloisRepQbar_conjugate_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:52:47.790204+00:00
-- url     : https://prove2.me/theorems/ae3dfd1e-6ae5-508c-a4ae-40ba6f5ac7b9
-- title:
--   T: hecke Galois Rep Qbar conjugate unique
-- statement:
--   The T construction uses the hecke Galois Rep Qbar conjugate unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisRepQbarConjugateUniqueStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisRepQbarConjugateUniqueStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisRepQbarConjugateUnique
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisRepQbarConjugateUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeGaloisRepQbar_conjugate_unique : ∀ D : D7, SumRepresentations.adm5 D → ∀ (i : D.nd.Loc) (x : D.nd.X i) (ρ ρ' : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* GL (Fin D.R.nV) (Qbar (D.nd.l i))), SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x ρ → SumRepresentations.At.IsHeckeGaloisQ D.nd D.naut i x ρ' → ∃ Pm : GL (Fin D.R.nV) (Qbar (D.nd.l i)), ∀ g, ρ' g = Pm⁻¹ * ρ g * Pm := by sorry

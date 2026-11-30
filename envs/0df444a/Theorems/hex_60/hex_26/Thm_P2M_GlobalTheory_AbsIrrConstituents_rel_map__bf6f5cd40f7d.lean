-- Prove2me | Theorems.hex_60.hex_26.Thm_P2M_GlobalTheory_AbsIrrConstituents_rel_map__bf6f5cd40f7d
-- name    : P2M_GlobalTheory_AbsIrrConstituents_rel_map__bf6f5cd40f7d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:05:18.350352+00:00
-- url     : https://prove2.me/theorems/60265581-a8a7-5143-972b-d5809b16bf64
-- title:
--   P2 M Global Theory Abs Irr Constituents rel map  bf6f5cd40f7d: P2 M Global Theory Abs Irr Constituents rel map  bf6f5cd40f7d
-- statement:
--   The P2 M Global Theory Abs Irr Constituents rel map  bf6f5cd40f7d construction uses the P2 M Global Theory Abs Irr Constituents rel map  bf6f5cd40f7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisLocalWeightsDeRham.lean#L70-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeGaloisLocalWeightsDeRham.lean#L70-L92

import Mathlib
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingPadicAlgClPlaceStatement
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteExtAbsIrrSubStatement
import Definitions.hex_51.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjDoubleBlockOfIsoSubspacesStatement
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AbsIrrConstituents

theorem P2M_GlobalTheory_AbsIrrConstituents_rel_map__bf6f5cd40f7d {k L Γ : Type} [Field k] [Field L] [Group Γ] (f : k →+* L) {a d u : ℕ} (h : d + d + u = a)
    (ρ : Γ →* GL (Fin a) k) (σ : Γ →* GL (Fin d) k) (υ : Γ →* GL (Fin u) k) (Pm : GL (Fin a) k)
    (hrel : ∀ g, ((Pm⁻¹ * ρ g * Pm : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) =
        Matrix.reindex (finCongr h) (finCongr h)
          ((SumRepresentations.At.sumRep (SumRepresentations.At.sumRep σ σ) υ g : GL (Fin (d + d + u)) k) : Matrix _ _ k)) :
    ∀ g, (((Units.map (f.mapMatrix : Matrix (Fin a) (Fin a) k →+* Matrix (Fin a) (Fin a) L).toMonoidHom Pm)⁻¹ *
        mapRep f ρ g * Units.map (f.mapMatrix : Matrix (Fin a) (Fin a) k →+* Matrix (Fin a) (Fin a) L).toMonoidHom Pm :
          GL (Fin a) L) : Matrix (Fin a) (Fin a) L) =
      Matrix.reindex (finCongr h) (finCongr h)
        ((SumRepresentations.At.sumRep (SumRepresentations.At.sumRep (mapRep f σ) (mapRep f σ)) (mapRep f υ) g : GL (Fin (d + d + u)) L) :
          Matrix _ _ L) := by sorry

alias «GlobalTheory».«AbsIrrConstituents».«rel_map'» := P2M_GlobalTheory_AbsIrrConstituents_rel_map__bf6f5cd40f7d

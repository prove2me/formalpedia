-- Prove2me | Theorems.hex_b4.hex_17.Thm_P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
-- name    : P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:57:09.883642+00:00
-- url     : https://prove2.me/theorems/b417b6a2-f550-58f7-89e9-8a9b1c49ddf3
-- title:
--   P2 M Sheet Decomposition Cov Sch gen Map germ  6ce6ccb1638c: P2 M Sheet Decomposition Cov Sch gen Map germ  6ce6ccb1638c
-- statement:
--   The P2 M Sheet Decomposition Cov Sch gen Map germ  6ce6ccb1638c construction uses the P2 M Sheet Decomposition Cov Sch gen Map germ  6ce6ccb1638c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/CoverRootsSch.lean#L93-L94

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovSch
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {X Y : Scheme.{0}} {F : Type} [Field F]
variable {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}

theorem P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c (q : Cpt ξ) (U : X.Opens) (hq : q.1 ∈ U) (hg : centre ξ ∈ U) (s : Γ(X, U)) :
    genMap ξ q (X.presheaf.germ U q.1 hq s) = val ξ U hg s := by sorry

alias «SheetDecomposition».«CovSch».«genMap_germ'» := P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c

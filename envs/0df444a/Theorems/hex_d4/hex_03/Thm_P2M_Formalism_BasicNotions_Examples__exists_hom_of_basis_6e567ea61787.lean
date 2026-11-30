-- Prove2me | Theorems.hex_d4.hex_03.Thm_P2M_Formalism_BasicNotions_Examples__exists_hom_of_basis_6e567ea61787
-- name    : P2M_Formalism_BasicNotions_Examples__exists_hom_of_basis_6e567ea61787
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:50:38.510024+00:00
-- url     : https://prove2.me/theorems/d403ff5c-853e-5686-8c90-3f4fcb6ffc85
-- title:
--   P2 M Formalism Basic Notions Examples  exists hom of basis 6e567ea61787: P2 M Formalism Basic Notions Examples  exists hom of basis 6e567ea61787
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists hom of basis 6e567ea61787 construction uses the P2 M Formalism Basic Notions Examples  exists hom of basis 6e567ea61787 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExistsHomOfBasis.lean#L91-L114

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain

theorem P2M_Formalism_BasicNotions_Examples__exists_hom_of_basis_6e567ea61787 {L S M ι : Type} [Field L] [Field S] [Field M] [Algebra L S] [Algebra L M]
    [IsAlgClosed M] (x : ι → S) (y : ι → M) (hx : IsTranscendenceBasis L x) (hy : AlgebraicIndependent L y) :
    Nonempty (S →ₐ[L] M) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_hom_of_basis» := P2M_Formalism_BasicNotions_Examples__exists_hom_of_basis_6e567ea61787

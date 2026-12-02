-- Prove2me | Theorems.hex_82.hex_ca.Thm_Besicovitch_gramCertificates_pUpper_21
-- name    : Besicovitch.gramCertificates_pUpper_21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:54.832188+00:00
-- url     : https://prove2.me/theorems/82caf831-90fd-5eb5-a52c-d8ca958c10ab
-- title:
--   Besicovitch: gram Certificates p Upper 21
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L559-L560
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L559-L560

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_21 :
    (gramCertificates 21).pUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_21

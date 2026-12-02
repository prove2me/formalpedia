-- Prove2me | Theorems.hex_80.hex_bc.Thm_Besicovitch_gramCertificates_pUpper_25
-- name    : Besicovitch.gramCertificates_pUpper_25
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:37.647838+00:00
-- url     : https://prove2.me/theorems/80bcd17e-0597-51d5-8325-b0bb6b96c598
-- title:
--   Besicovitch: gram Certificates p Upper 25
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L607-L608
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L607-L608

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_25 :
    (gramCertificates 25).pUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_25
